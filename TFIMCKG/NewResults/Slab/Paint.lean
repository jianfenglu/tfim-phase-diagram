module

public import TFIMCKG.NewResults.Slab.Cycle
public import TFIMCKG.NewResults.Slab.Port
public import TFIMCKG.NewResults.Queries.Increment

/-!
# Resampling two complete columns of the time circle

Keep the exterior fixed and list the two columns separately. The swap
identity counts every coloring with the same multiplicity. Including
every touching spatial interaction of the doubled model costs at most
16 K, independently of volume, boundary and mesh.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {L M : ℕ} {b : Boundary} {i j : Site L}

abbrev SlabTrace (M : ℕ) := Fin (M+1) → Bool
abbrev SlabTraces (M : ℕ) := SlabTrace M × SlabTrace M

def slabExterior (i j : Site L) : Set (FKTrotterVertex L M) :=
  {v | v.1 ≠ i ∧ v.1 ≠ j}

def slabPaint (i j : Site L) (c : SpinConfig (FKTrotterVertex L M)) (u : SlabTraces M) :
    SpinConfig (FKTrotterVertex L M) :=
  fun v => if v.1 = i then u.1 v.2 else if v.1 = j then u.2 v.2 else c v

theorem slabPaint_eqOn (i j : Site L) (c : SpinConfig (FKTrotterVertex L M)) (u : SlabTraces M) :
    Set.EqOn (slabPaint i j c u) c (slabExterior i j) := by
  intro v hv
  simp only [slabPaint, ite_eq_right hv.1, ite_eq_right hv.2]

@[simp] theorem slabPaint_left (i j : Site L) (c : SpinConfig (FKTrotterVertex L M))
    (u : SlabTraces M) (t : Fin (M+1)) : slabPaint i j c u (i,t) = u.1 t :=
  ite_eq_left rfl

theorem slabPaint_right (hij : i ≠ j) (c : SpinConfig (FKTrotterVertex L M))
    (u : SlabTraces M) (t : Fin (M+1)) : slabPaint i j c u (j,t) = u.2 t := by
  simp only [slabPaint,ite_eq_right hij.symm,ite_true]

theorem slabPaint_swap (hij : i ≠ j) (c : SpinConfig (FKTrotterVertex L M)) (u : SlabTraces M) :
    slabPaint j i c u.swap = slabPaint i j c u := by
  funext v
  simp only [slabPaint,Prod.fst_swap,Prod.snd_swap]
  split_ifs <;> grind

def slabExtract (i j : Site L) (c : SpinConfig (FKTrotterVertex L M)) : SlabTraces M :=
  (fun t => c (i,t), fun t => c (j,t))

theorem sum_slabPaint (hij : i ≠ j) (F : SpinConfig (FKTrotterVertex L M) → ℝ) :
    (∑ c, ∑ u, F (slabPaint i j c u)) = Fintype.card (SlabTraces M) * ∑ c, F c := by
  let f (p : SpinConfig (FKTrotterVertex L M) × SlabTraces M) :=
    (slabPaint i j p.1 p.2, slabExtract i j p.1)
  have hi : Function.Involutive f := by
    rintro ⟨c,u⟩
    apply Prod.ext
    · funext v
      dsimp only [f,slabPaint,slabExtract]
      split_ifs <;> subst_vars <;> grind
    · change slabExtract i j (slabPaint i j c u) = u
      simp only [slabExtract,slabPaint_left,slabPaint_right hij,Prod.mk.eta]
  have h := Equiv.sum_comp (hi.toPerm f) (fun p => F p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa only [Function.Involutive.coe_toPerm, f, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] using h

/-- Discard only the spatial edges meeting at least one of the two columns. -/
def slabTouch (i j : Site L) : FKTrotterEdge L M b → Prop
  | .inl (e,_) => e.val ∈ disorderedTouchedBonds b {i,j}
  | .inr _ => False

theorem not_slabTouch_iff (i j : Site L) (e : ↥(bonds L b)) (t : Fin (M+1)) :
    ¬slabTouch i j (.inl (e,t)) ↔
      ((fkSpatialEdgePair e).1,t) ∈ slabExterior i j ∧
      ((fkSpatialEdgePair e).2,t) ∈ slabExterior i j := by
  have he : e.val ∈ disorderedTouchedBonds b {i,j} ↔ ¬Disjoint e.val {i,j} := by
    simp only [disorderedTouchedBonds,Finset.mem_filter,e.property,true_and]
  rw [slabTouch, he,not_not,fkSpatialEdgePair_unordered]
  simp [slabExterior, and_assoc]
  grind

theorem simonCrossing_slabExterior (i j : Site L) (e : FKTrotterEdge L M b)
    (he : simonCrossing fkTrotterSrc fkTrotterDst (slabExterior i j) e) :
    slabTouch i j e := by
  rcases e with ⟨z,t⟩ | ⟨x,t⟩
  · by_contra hn
    obtain ⟨h₁,h₂⟩ := (not_slabTouch_iff i j z t).mp hn
    apply he.2
    unfold simonOuter
    split
    · exact h₂
    · exact h₁
  · by_cases h : x ≠ i ∧ x ≠ j <;>
      simp [simonCrossing,simonInner,simonOuter,fkTrotterSrc,fkTrotterDst,slabExterior,h] at he

def slabCharge (i j : Site L) (J : FKTrotterEdge L M b → ℝ) (e : FKTrotterEdge L M b) : ℝ :=
  if slabTouch i j e then 2 * J e else 0

theorem replicaCrossCost_le_slabCharge (i j : Site L)
    {J : FKTrotterEdge L M b → ℝ} (hJ : ∀ e, 0 ≤ J e) :
    replicaCrossCost fkTrotterSrc fkTrotterDst (slabExterior i j) J ≤
      ∑ e, slabCharge i j J e := by
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases he : simonCrossing fkTrotterSrc fkTrotterDst (slabExterior i j) e
  · rw [ite_eq_left he,slabCharge,ite_eq_left (simonCrossing_slabExterior i j e he)]
  rw [ite_eq_right he,slabCharge]
  split
  · exact mul_nonneg (by norm_num) (hJ _)
  · exact le_rfl

theorem sum_slabCharge_le (i j : Site L) (b : Boundary) {K : ℝ} (hK : 0 ≤ K)
    {u : Fin (M+1) → ℝ} (hu : ∀ t, u t ≤ K) (g : ℝ) :
    ∑ e, slabCharge i j (slabCycleCoupling (b := b) g u) e ≤ 16 * K := by
  let T := disorderedTouchedBonds b {i,j}
  have hT : T.card ≤ 8 := by
    refine (card_disorderedTouchedBonds_le b {i,j}).trans ?_
    have : ({i,j} : Finset (Site L)).card ≤ 2 := by
      simpa using Finset.card_insert_le i ({j} : Finset (Site L))
    omega
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have hz (x : Site L) (t : Fin (M+1)) :
      slabCharge i j (slabCycleCoupling (b := b) g u) (.inr (x,t)) = 0 :=
    ite_eq_right (fun h => h)
  have hsp (e : ↥(bonds L b)) (t : Fin (M+1)) :
      slabCharge i j (slabCycleCoupling (b := b) g u) (.inl (e,t)) =
        if e.val ∈ T then 2 * (u t / (↑(M+1 : ℕ) : ℝ)) else 0 := by
    rw [slabCharge]
    by_cases he : e.val ∈ T
    · rw [ite_eq_left (show slabTouch i j (.inl (e,t)) from he),ite_eq_left he]
      rfl
    · rw [ite_eq_right (show ¬slabTouch i j (.inl (e,t)) from he),ite_eq_right he]
  simp only [hz,hsp,Finset.sum_const_zero,add_zero]
  have h (e : ↥(bonds L b)) :
      ∑ t, (if e.val ∈ T then 2 * (u t / (↑(M+1 : ℕ) : ℝ)) else 0) ≤
        if e.val ∈ T then 2 * K else 0 := by
    by_cases he : e.val ∈ T
    · simp only [ite_eq_left he]
      refine (Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hu t) (Nat.cast_nonneg (α := ℝ) (M+1)))
        (show (0:ℝ) ≤ 2 by norm_num))).trans_eq ?_
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    · simp only [ite_eq_right he,Finset.sum_const_zero,le_refl]
  refine (Finset.sum_le_sum fun e _ => h e).trans ?_
  rw [← Finset.sum_subtype (bonds L b) (fun _ => Iff.rfl)
    (fun e => if e ∈ T then 2*K else 0), ← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
  have hs : (bonds L b).filter (· ∈ T) ⊆ T := fun e he => (Finset.mem_filter.mp he).2
  have hc := (Finset.card_le_card hs).trans hT
  have hc' : (((bonds L b).filter (· ∈ T)).card : ℝ) ≤ 8 := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_right hc' (mul_nonneg (by norm_num) hK)).trans_eq (by ring)

end TFIMCKG
