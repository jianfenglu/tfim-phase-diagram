module

public import TFIMCKG.OrderedPoissonStripLimit

/-! Under all-plus column pins the FK fugacity is two raised to the
number of intrinsic clusters avoiding all pinned columns. This
statistic, unlike an imposed boundary shortcut, is stable under exact
time subdivision. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical BigOperators NNReal Topology

section ClusterColors
variable {V E : Type*}

def fkUnpinnedCluster (src dst : E → V) (a : E → Bool) (P : Set V) :=
  {q : Quotient (fkClusterSetoid src dst a) // ∀ x ∈ P, Quotient.mk _ x ≠ q}

def fkUnpinnedColoringAux (src dst : E → V) (a : E → Bool) (P : Set V) :
    {c : Quotient (fkClusterSetoid src dst a) → Bool // ∀ x ∈ P, c (Quotient.mk _ x) = true} ≃
      (fkUnpinnedCluster src dst a P → Bool) where
  toFun f q := f.1 q.1
  invFun f := by
    let color (q : Quotient (fkClusterSetoid src dst a)) : Bool :=
      if h : ∀ x ∈ P, Quotient.mk _ x ≠ q then f ⟨q,h⟩ else true
    refine ⟨color,?_⟩
    intro x hx
    have hn : ¬ ∀ y ∈ P, Quotient.mk (fkClusterSetoid src dst a) y ≠ Quotient.mk _ x :=
      fun h => h x hx rfl
    simp [color,hn]
  left_inv f := by
    apply Subtype.ext
    funext q
    change (if h : ∀ x ∈ P, Quotient.mk _ x ≠ q then f.1 (⟨q,h⟩ : fkUnpinnedCluster src dst a P).1
      else true) = f.1 q
    split
    · rfl
    · rename_i h
      push Not at h
      obtain ⟨x,hx,he⟩ := h
      rw [← he,f.2 x hx]
  right_inv f := by
    funext q
    exact dite_eq_left q.2

def fkUnpinnedColoring (src dst : E → V) (a : E → Bool) (P : Set V) :
    {s : V → Bool // fkColorCompatible src dst a s ∧ ∀ x ∈ P, s x = true} ≃
      (fkUnpinnedCluster src dst a P → Bool) := by
  let B := {s : V → Bool // fkColorCompatible src dst a s}
  let f := fkClusterColorEquiv src dst a
  have h (s : B) : (∀ x ∈ P, s.1 x = true) ↔ ∀ x ∈ P, f s (Quotient.mk _ x) = true := by
    simp [f,fkClusterColorEquiv]
  let e : {s : V → Bool // fkColorCompatible src dst a s ∧ ∀ x ∈ P, s x = true} ≃
      {s : B // ∀ x ∈ P, s.1 x = true} := { 
    toFun s := ⟨⟨s.1,s.2.1⟩,s.2.2⟩
    invFun s := ⟨s.1.1,s.1.2,s.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact e.trans ((Equiv.subtypeEquiv f h).trans (fkUnpinnedColoringAux src dst a P))

variable [Fintype V] [Fintype E]

/-- The physical plus-pinned bond marginal is exactly this cluster
fugacity times the untampered product bond law. -/
theorem fkPinnedBondWeight_plus_eq_unpinned_count (src dst : E → V) (lo hi : Finset V)
    (J : E → ℝ) (a : E → Bool) :
    fkPinnedBondWeight src dst lo hi J true a =
      (2:ℝ)^Nat.card (fkUnpinnedCluster src dst a (↑lo ∪ ↑hi)) * fkBondWeight J a := by
  classical
  unfold fkPinnedBondWeight fkJointWeight
  simp_rw [← ite_and]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  let P := (↑lo ∪ ↑hi : Set V)
  have heq (s : V → Bool) : (fkPins lo hi true s ∧ fkColorCompatible src dst a s) ↔
      (fkColorCompatible src dst a s ∧ ∀ x ∈ P, s x = true) := by
    unfold fkPins
    constructor
    · rintro ⟨⟨hl,hh⟩,hc⟩
      refine ⟨hc,fun x hx => ?_⟩
      exact hx.elim (hl x) (hh x)
    · rintro ⟨hc,hp⟩
      exact ⟨⟨fun x hx => hp x (.inl hx),fun x hx => hp x (.inr hx)⟩,hc⟩
  have hcard : ((Finset.univ : Finset (V → Bool)).filter
    (fun s => fkPins lo hi true s ∧ fkColorCompatible src dst a s)).card =
    2 ^ Nat.card (fkUnpinnedCluster src dst a P) := by
    let A := {s : V → Bool // fkPins lo hi true s ∧ fkColorCompatible src dst a s}
    let B := {s : V → Bool // fkColorCompatible src dst a s ∧ ∀ x ∈ P, s x = true}
    let e : A ≃ B := Equiv.subtypeEquiv (Equiv.refl _) heq
    let _ : Fintype (fkUnpinnedCluster src dst a P) := by
      unfold fkUnpinnedCluster
      exact Fintype.ofFinite _
    calc
      _ = Fintype.card A := (Fintype.card_of_subtype _ (by simp)).symm
      _ = Fintype.card B := Fintype.card_congr e
      _ = _ := by
        rw [Fintype.card_congr (fkUnpinnedColoring src dst a P),Fintype.card_fun,Fintype.card_bool,
          Nat.card_eq_fintype_card]
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat]

end ClusterColors

section Subdivision
variable {V E : Type*}

/-- Cutting the continuum graph into more empty time cells changes
neither which components touch a pinned spatial column nor the
physical number of components with a free spin color. -/
theorem fkUniformMesh_unpinnedClusterCount {L N : ℕ} (m : Fin (L+1) → Fin (N+1))
    (hm : StrictMono m) (hmax : m (Fin.last L) = Fin.last N) (src dst : E → V)
    (bridge : E × Fin (L+1) → Bool) (death : V × Fin (L+1) → Bool) (P : Set V) :
    Nat.card (fkUnpinnedCluster (markedSrc src) (markedDst dst (fun i : Fin (N+1) => i+1))
      (markedOpen (meshMarkedBits m bridge) (meshMarkedBits m death)) (Prod.fst ⁻¹' P)) =
    Nat.card (fkUnpinnedCluster (markedSrc src) (markedDst dst (fun i : Fin (L+1) => i+1))
      (markedOpen bridge death) (Prod.fst ⁻¹' P)) := by
  let Q := meshMarkedEquiv m hm hmax
  let S := fkClusterSetoid (markedSrc src) (markedDst dst (fun i : Fin (N+1) => i+1))
      (markedOpen (meshMarkedBits m bridge) (meshMarkedBits m death))
  let T := fkClusterSetoid (markedSrc src) (markedDst dst (fun i : Fin (L+1) => i+1))
      (markedOpen bridge death)
  let p (a : V × Fin (N+1)) : V × Fin (L+1) := (a.1,(Q.symm a.2).1)
  have h (a b : V × Fin (N+1)) : S.r a b ↔ T.r (p a) (p b) :=
    fkUniformMesh_markedConnected_iff m hm hmax src dst bridge death a.1 b.1 a.2 b.2
  let f : Quotient S → Quotient T := Quotient.map p (fun x y hxy => (h x y).mp hxy)
  have hinj : Function.Injective f := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro hx
        exact Quotient.sound ((h x y).mpr (Quotient.exact hx))
  have hsur : Function.Surjective f := by
    intro y
    induction y using Quotient.inductionOn with
    | _ y =>
      obtain ⟨a,t⟩ := y
      refine ⟨Quotient.mk _ (a,Q ⟨t,0⟩),?_⟩
      change Quotient.mk T (a,(Q.symm (Q ⟨t,0⟩)).1) = Quotient.mk T (a,t)
      rw [Equiv.symm_apply_apply]
  let e := Equiv.ofBijective f ⟨hinj,hsur⟩
  apply Nat.card_congr (Equiv.subtypeEquiv e _)
  intro a
  constructor
  · intro ha y hy hya
    rcases y with ⟨v,t⟩
    let z : V × Fin (N+1) := (v,Q ⟨t,0⟩)
    have hz : p z = (v,t) := by
      change (v,(Q.symm (Q ⟨t,0⟩)).1) = (v,t)
      rw [Equiv.symm_apply_apply]
    have hz' : z ∈ Prod.fst ⁻¹' P := hy
    apply ha z hz'
    apply hinj
    change Quotient.mk T (p z) = e a
    rwa [hz]
  · intro ha x hx hxa
    apply ha (p x) hx
    exact congrArg f hxa

end Subdivision

end TFIMCKG
