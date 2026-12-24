module

public import TFIMCKG.OrderedMeshIndex

/-! Deterministic uniform-mesh/cyclic-mark correspondence, exact for any
sample with distinct marked bins. Bridges and ghosts are at the marked
vertex, and deaths close the outgoing time edge, including the seam. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical

variable {V E : Type*} {N L : ℕ}

def meshMarkedBits {A : Type*} (m : Fin (L+1) → Fin (N+1))
    (a : A × Fin (L+1) → Bool) (z : A × Fin (N+1)) : Bool :=
  decide (∃ i, m i = z.2 ∧ a (z.1,i) = true)

theorem meshMarkedBits_at_mark {A : Type*} (m : Fin (L+1) → Fin (N+1)) (hm : StrictMono m)
    (a : A × Fin (L+1) → Bool) (x : A) (i : Fin (L+1)) :
    meshMarkedBits m a (x,m i) = a (x,i) := by
  have he : (∃ j, m j = m i ∧ a (x,j) = true) ↔ a (x,i) = true := by
    constructor
    · rintro ⟨j,hj,ha⟩
      rwa [hm.injective hj] at ha
    · intro h
      exact ⟨i,rfl,h⟩
  cases h : a (x,i) <;> simp [meshMarkedBits,he,h]

private theorem meshMarkedBits_notAtMark {A : Type*} (m : Fin (L+1) → Fin (N+1)) (hm : StrictMono m)
    (a : A × Fin (L+1) → Bool) (x : A) (z : ExpandedTime (meshMarkedLength m))
    (hz : z.2.val < meshMarkedLength m z.1) : meshMarkedBits m a (x,meshMarkedEmbed m hm z) = false := by
  unfold meshMarkedBits
  apply decide_eq_false
  rintro ⟨i,hi,_⟩
  have he := (meshMarkedEmbed_injective m hm) ((meshMarkedEmbed_last m hm i).trans hi)
  cases he
  simp at hz

private theorem meshMarkedTemporal_open (m : Fin (L+1) → Fin (N+1)) (hm : StrictMono m)
    (bridge : E × Fin (L+1) → Bool) (death : V × Fin (L+1) → Bool)
    (x : V) (z : ExpandedTime (meshMarkedLength m)) :
    markedOpen (meshMarkedBits m bridge) (meshMarkedBits m death)
        (.inr (x,meshMarkedEmbed m hm z)) =
      expandedMarkedOpen (meshMarkedLength m) bridge death (.inr (x,z)) := by
  rcases z with ⟨i,j⟩
  by_cases hj : j.val < meshMarkedLength m i
  · have hz := meshMarkedBits_notAtMark m hm death x ⟨i,j⟩ hj
    simp [markedOpen,expandedMarkedOpen,hj,hz]
  · have he : j = Fin.last (meshMarkedLength m i) := by
      apply Fin.ext
      have h := j.isLt
      simp
      omega
    subst j
    simp [markedOpen,expandedMarkedOpen,meshMarkedEmbed_last,meshMarkedBits_at_mark m hm]

/-- The exact projected configuration on the ordinary uniform grid has
the same intrinsic paths as the marked circle, with the appropriate
phases for arbitrary queried endpoints. -/
theorem fkUniformMesh_markedConnected_iff (m : Fin (L+1) → Fin (N+1)) (hm : StrictMono m)
    (hmax : m (Fin.last L) = Fin.last N) (src dst : E → V)
    (bridge : E × Fin (L+1) → Bool) (death : V × Fin (L+1) → Bool)
    (x y : V) (z w : Fin (N+1)) :
    fkIntrinsicConnected (markedSrc src) (markedDst dst (fun i : Fin (N+1) => i+1))
      (markedOpen (meshMarkedBits m bridge) (meshMarkedBits m death)) (x,z) (y,w) ↔
    fkIntrinsicConnected (markedSrc src) (markedDst dst (fun i : Fin (L+1) => i+1))
      (markedOpen bridge death) (x,((meshMarkedEquiv m hm hmax).symm z).1)
      (y,((meshMarkedEquiv m hm hmax).symm w).1) := by
  let Q := meshMarkedEquiv m hm hmax
  let S := expandedMarkedSrc (meshMarkedLength m) src
  let T := expandedMarkedDst (meshMarkedLength m) dst (fun i => i+1)
  let A := expandedMarkedOpen (meshMarkedLength m) bridge death
  let U := markedSrc (P := Fin (N+1)) src
  let W := markedDst dst (fun i : Fin (N+1) => i+1)
  let B := markedOpen (meshMarkedBits m bridge) (meshMarkedBits m death)
  let p (z : V × ExpandedTime (meshMarkedLength m)) : V × Fin (N+1) := (z.1,Q z.2)
  have hproj (e : ExpandedMarkedEdge V E _ (meshMarkedLength m)) (he : A e = true) :
      fkIntrinsicConnected U W B (p (S e)) (p (T e)) := by
    rcases e with ⟨e,i⟩|⟨a,r⟩
    · refine Relation.EqvGen.rel _ _ ⟨.inl (e,m i),?_,?_,?_⟩
      · change meshMarkedBits m bridge (e,m i) = true
        rw [meshMarkedBits_at_mark m hm]
        exact he
      · change (src e,m i) = (src e,meshMarkedEmbed m hm ⟨i,Fin.last _⟩)
        rw [meshMarkedEmbed_last]
      · change (dst e,m i) = (dst e,meshMarkedEmbed m hm ⟨i,Fin.last _⟩)
        rw [meshMarkedEmbed_last]
    · refine Relation.EqvGen.rel _ _ ⟨.inr (a,Q r),?_,rfl,?_⟩
      · exact (meshMarkedTemporal_open m hm bridge death a r).trans he
      · change (a,Q r + 1) = (a,Q (expandedMarkedNext (meshMarkedLength m) (fun i => i+1) r))
        have hs : Q (expandedMarkedNext (meshMarkedLength m) (fun i => i+1) r) = Q r + 1 :=
          meshMarkedEmbed_succ m hm hmax r
        rw [hs]
  have hlift (e : MarkedEdge V E (Fin (N+1))) (he : B e = true) :
      ∃ f, A f = true ∧ p (S f) = U e ∧ p (T f) = W e := by
    rcases e with ⟨e,i⟩|⟨a,r⟩
    · change meshMarkedBits m bridge (e,i) = true at he
      obtain ⟨j,rfl,hj⟩ := of_decide_eq_true he
      refine ⟨.inl (e,j),hj,?_,?_⟩
      · change (src e,meshMarkedEmbed m hm ⟨j,Fin.last _⟩) = (src e,m j)
        rw [meshMarkedEmbed_last]
      · change (dst e,meshMarkedEmbed m hm ⟨j,Fin.last _⟩) = (dst e,m j)
        rw [meshMarkedEmbed_last]
    · let t := Q.symm r
      have hr : Q t = r := Q.apply_symm_apply r
      refine ⟨.inr (a,t),?_,?_,?_⟩
      · change expandedMarkedOpen (meshMarkedLength m) bridge death (.inr (a,t)) = true
        rw [← meshMarkedTemporal_open m hm bridge death a t]
        change B (.inr (a,Q t)) = true
        rw [hr]
        exact he
      · change (a,Q t) = (a,r)
        rw [hr]
      · change (a,Q (expandedMarkedNext (meshMarkedLength m) (fun i => i+1) t)) = (a,r+1)
        have hs : Q (expandedMarkedNext (meshMarkedLength m) (fun i => i+1) t) = Q t + 1 :=
          meshMarkedEmbed_succ m hm hmax t
        rw [hs, hr]
  have hh := fkIntrinsicConnected_contract_iff S T U W A B p
    (fun ⟨a,r⟩ => ⟨(a,Q.symm r),by simp [p]⟩)
    (fun ⟨a,r⟩ ⟨b,q⟩ h => by
      have h₁ := congrArg Prod.fst h
      have h₂ := Q.injective (congrArg Prod.snd h)
      change a = b at h₁
      subst b
      change r = q at h₂
      subst q
      exact Relation.EqvGen.refl _) hproj hlift
    (x := (x,Q.symm z)) (y := (y,Q.symm w))
  have hpz : p (x,Q.symm z) = (x,z) := by simp [p]
  have hpw : p (y,Q.symm w) = (y,w) := by simp [p]
  rw [hpz,hpw] at hh
  exact hh.symm.trans (fkExpandedMarkedConnected_iff _ _ _ _ _ _)

/-- Ordinary-mesh and compressed marked FK cluster factors are exactly
the same on a collision-free marked configuration. -/
theorem fkUniformMesh_markedClusterCount (m : Fin (L+1) → Fin (N+1)) (hm : StrictMono m)
    (hmax : m (Fin.last L) = Fin.last N) (src dst : E → V)
    (bridge : E × Fin (L+1) → Bool) (death : V × Fin (L+1) → Bool) :
    Nat.card (Quotient (fkClusterSetoid (markedSrc src) (markedDst dst (fun i : Fin (N+1) => i+1))
      (markedOpen (meshMarkedBits m bridge) (meshMarkedBits m death)))) =
    Nat.card (Quotient (fkClusterSetoid (markedSrc src) (markedDst dst (fun i : Fin (L+1) => i+1))
      (markedOpen bridge death))) := by
  let Q := meshMarkedEquiv m hm hmax
  let S := fkClusterSetoid (markedSrc src) (markedDst dst (fun i : Fin (N+1) => i+1))
      (markedOpen (meshMarkedBits m bridge) (meshMarkedBits m death))
  let T := fkClusterSetoid (markedSrc src) (markedDst dst (fun i : Fin (L+1) => i+1))
      (markedOpen bridge death)
  let p (a : V × Fin (N+1)) : V × Fin (L+1) := (a.1,(Q.symm a.2).1)
  have h (a b : V × Fin (N+1)) : S.r a b ↔ T.r (p a) (p b) :=
    fkUniformMesh_markedConnected_iff m hm hmax src dst bridge death a.1 b.1 a.2 b.2
  let f : Quotient S → Quotient T := Quotient.map p (fun x y hxy => (h x y).mp hxy)
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro hx
        exact Quotient.sound ((h x y).mpr (Quotient.exact hx))
  · intro y
    induction y using Quotient.inductionOn with
    | _ y =>
      obtain ⟨a,t⟩ := y
      refine ⟨Quotient.mk _ (a,Q ⟨t,0⟩),?_⟩
      change Quotient.mk T (a,(Q.symm (Q ⟨t,0⟩)).1) = Quotient.mk T (a,t)
      rw [Equiv.symm_apply_apply]

/-- Every finite strictly time-ordered marked sample on the half-open
circle has a canonical strictly ordered uniform-mesh representation,
with an extra terminal marker. In particular time zero is allowed. -/
theorem eventually_exists_uniformMarkedBins {L : ℕ} (t : Fin L → ℝ)
    (ht : StrictMono t) (hunit : ∀ i, 0 ≤ t i ∧ t i < 1) :
    ∀ᶠ N : ℕ in atTop, ∃ m : Fin (L+1) → Fin (N+1), StrictMono m ∧
      m (Fin.last L) = Fin.last N ∧
      ∀ i : Fin L, (m i.castSucc).val = (fkTimeBin (N+1) (t i)).toNat := by
  have he : ∀ᶠ N : ℕ in atTop, ∀ i, fkTimeBin (N+1) (t i) < (N:ℤ) := by
    apply Filter.eventually_all.mpr
    intro i
    let δ := 1-t i
    have hp : 0 < δ := sub_pos.mpr (hunit i).2
    obtain ⟨n,hn⟩ := exists_nat_gt δ⁻¹
    apply Filter.eventually_atTop.mpr
    refine ⟨n, fun N hN => ?_⟩
    have hcast : (n:ℝ) < (N:ℝ)+1 := by exact_mod_cast (show n < N+1 by omega)
    have hu : 1 < ((N:ℝ)+1)*δ := by
      simpa only [inv_mul_cancel₀ hp.ne'] using mul_lt_mul_of_pos_right (hn.trans hcast) hp
    unfold fkTimeBin
    apply Int.floor_lt.mpr
    push_cast
    dsimp [δ] at hu
    rw [mul_sub,mul_one] at hu
    linarith
  have hs : Tendsto (fun N : ℕ => N+1) atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  filter_upwards [hs.eventually (eventually_fkTimeBin_preserves_order t),he] with N hN hB
  have hpos (i : Fin L) : 0 ≤ fkTimeBin (N+1) (t i) :=
    (fkTimeBin_bounds (show 0 < N+1 from Nat.succ_pos N) (hunit i).1 (hunit i).2).1
  let f (i : Fin L) : Fin (N+1) :=
    ⟨(fkTimeBin (N+1) (t i)).toNat,by
      have h0 := hpos i
      have hh := hB i
      omega⟩
  let m : Fin (L+1) → Fin (N+1) := Fin.snoc (α := fun _ => Fin (N+1)) f (Fin.last N)
  have hLt (i : Fin L) : f i < Fin.last N := by
    change (fkTimeBin (N+1) (t i)).toNat < N
    have h0 := hpos i
    have hh := hB i
    omega
  have hm : StrictMono m := by
    intro i j hi
    induction i using Fin.lastCases with
    | last => exact False.elim ((not_lt_of_ge (Fin.le_last _)) hi)
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa [m] using hLt i
      | cast j =>
        simp only [m,Fin.snoc_castSucc]
        have hl := hN i j (ht (by simpa using hi))
        have h0 := hpos i
        have h1 := hpos j
        change (fkTimeBin (N+1) (t i)).toNat < (fkTimeBin (N+1) (t j)).toNat
        omega
  exact ⟨m,hm,by simp [m],fun i => by simp [m,f]⟩

end TFIMCKG
