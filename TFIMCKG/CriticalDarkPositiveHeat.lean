module
public import TFIMCKG.CriticalDarkPhysicalIntegral
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! A cut by spatial centers is still a positive parent (but need
not be primitive or have the same kernel). Its heat is symmetric and
contractive on every vector. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory NormedSpace
open scoped InnerProductSpace CStarAlgebra ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem criticalPositiveHeat_symm_and_contract
    (P : H→L[ℂ]H) (hP : P.IsPositive) (t : ℝ) (ht : 0≤t) :
    (exp (t•(-P))).IsSymmetric ∧ ‖exp (t•(-P))‖≤1 := by
  let Q := t•P
  have hQ : 0≤Q := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    change ((t:ℂ)•P).IsPositive
    exact hP.smul_of_nonneg (by exact_mod_cast ht)
  have hQs := (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ).isSelfAdjoint
  have he : cfc (fun s : ℝ=>Real.exp (-s)) Q=exp (t•(-P)) := by
    rw [cfc_comp_neg Real.exp Q (Real.continuous_exp.continuousOn) hQs,
      CFC.real_exp_eq_normedSpace_exp hQs.neg]
    simp only [Q,smul_neg]
  rw [←he]
  refine ⟨(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (cfc_predicate _ Q)),?_⟩
  apply norm_cfc_le zero_le_one
  intro s hs
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (spectrum_nonneg_of_nonneg hQ hs))

end TFIMCKG
