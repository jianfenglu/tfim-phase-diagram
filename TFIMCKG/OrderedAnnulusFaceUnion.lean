module
public import TFIMCKG.OrderedAnnulusNormalizeStopping
public import Mathlib.Order.Filter.Finite

/-! Eventual estimates for the finitely many geometric face windows
can be synchronized before taking M→∞, and summed under the same
ambient normalized physical law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical BigOperators

theorem orderedAnnulus_face_union
    {E V I : Type*} [Fintype E] [Fintype V]
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0≤J e)
    (F : Finset I) (P : I → (E → Bool) → Prop) (u : ℝ)
    (h : ∀ i ∈ F, fkFreeAverage s d J (fun a => if ¬P i a then 1 else 0) ≤ u) :
    fkFreeAverage s d J (fun a => if ¬ (∀ i ∈ F, P i a) then 1 else 0) ≤ F.card*u := by
  let w := fkFreeBondMarginal s d J
  let Z := fkFreePartition s d J
  have hz : 0<Z := fkFreePartition_pos s d J hJ
  have hs (a : E → Bool) :
      (if ¬ (∀ i ∈ F, P i a) then (1:ℝ) else 0) ≤ ∑ i ∈ F, if ¬P i a then 1 else 0 := by
    by_cases ha : ∀ i ∈ F, P i a
    · rw [ite_eq_right (not_not.mpr ha)]
      exact Finset.sum_nonneg (fun j hj => by split <;> norm_num)
    · rw [ite_eq_left ha]
      push_neg at ha
      obtain ⟨i,hi,hP⟩ := ha
      have hs := Finset.single_le_sum
        (f:=fun j : I => if ¬P j a then (1:ℝ) else 0)
        (fun j _ => by split <;> norm_num) hi
      simpa only [ite_eq_left hP] using hs
  have hN : (∑ a, w a*(if ¬ (∀ i ∈ F, P i a) then (1:ℝ) else 0)) ≤
      ∑ i ∈ F, ∑ a,w a*(if ¬P i a then (1:ℝ) else 0) := by
    calc
      _ ≤ ∑ a, w a*∑ i ∈ F, if ¬P i a then (1:ℝ) else 0 :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hs a) (fkFreeBondMarginal_nonneg s d J hJ a))
      _ = _ := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hL (i : I) (hi : i ∈ F) : (∑ a, w a*(if ¬P i a then (1:ℝ) else 0)) ≤ u*Z :=
    (div_le_iff₀ hz).mp (h i hi)
  unfold fkFreeAverage
  apply (div_le_iff₀ hz).mpr
  refine hN.trans ((Finset.sum_le_sum hL).trans_eq ?_)
  simp [mul_assoc]

theorem orderedAnnulus_finite_mesh_threshold {I : Type*} (F : Finset I) (P : ℕ → I → Prop)
    (h : ∀ i ∈ F, ∀ᶠ M in atTop, P M i) :
    ∀ᶠ M in atTop, ∀ i ∈ F, P M i :=
  F.eventually_all.mpr h

end TFIMCKG
