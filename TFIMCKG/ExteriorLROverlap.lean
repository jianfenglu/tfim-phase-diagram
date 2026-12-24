module
public import TFIMCKG.ExteriorDoubledCutSupport

/-! Exact dropped terms in the LR commutator equation. This uses the already
verified doubled support algebra, not a signal velocity assumption. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exterior_lr_doubled_local_disjoint_commute
    {S T : Set ι} (hST : Disjoint S T)
    {A B : ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι}
    (hA : exteriorDoubledLocalCLM S A) (hB : exteriorDoubledLocalCLM T B) :
    Commute A B := by
  obtain ⟨F,hF,hA⟩ := hA
  obtain ⟨G,hG,hB⟩ := hB
  have he := spinDoubledAlgebra_disjoint hST hF hG
  change A*B=B*A
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨X,rfl⟩ := (gaussianVectorizeEquiv _).surjective v
  change A (B (gaussianVectorizeEquiv _ X))=B (A (gaussianVectorizeEquiv _ X))
  simp only [hA,hB]
  exact congrArg (gaussianVectorizeEquiv _) (LinearMap.congr_fun he.eq X)

/-- Exact sum of derivative terms whose support overlaps the static test. -/
theorem exterior_lr_exact_overlap_sum
    {j : Type*} [Fintype j] (S : Set ι) (Z : j→Set ι)
    (A : ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι)
    (F : j→ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι)
    (hA : exteriorDoubledLocalCLM S A) (hF : ∀j,exteriorDoubledLocalCLM (Z j) (F j)) :
    let T := ∑ j,F j
    let Tₛ := by classical exact ∑ j,if Disjoint S (Z j) then 0 else F j
    A*T-T*A=A*Tₛ-Tₛ*A := by
  classical
  intro T Tₛ
  change A*(∑ j,F j)-(∑ j,F j)*A=
    A*(∑ j,if Disjoint S (Z j) then 0 else F j)-
    (∑ j,if Disjoint S (Z j) then 0 else F j)*A
  simp only [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hd : Disjoint S (Z j)
  · simp only [if_pos hd,mul_zero,zero_mul,sub_self]
    exact sub_eq_zero.mpr (exterior_lr_doubled_local_disjoint_commute hd hA (hF j)).eq
  · simp only [if_neg hd]

end TFIMCKG
