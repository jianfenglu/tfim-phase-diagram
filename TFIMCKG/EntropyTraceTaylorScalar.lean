module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Scalar Taylor estimate uniform on a compact interval. Splitting by the
spectral difference, rather than by any eigenvalue gap, allows degeneracy
and zero eigenvalues in the matrix application. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set

theorem entropyTrace_scalar_taylor_bound (f f' : ℝ→ℝ)
    (hD : ∀ x,HasDerivAt f (f' x) x) (hC : Continuous f')
    (a b ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈Icc a b, ∀ y∈Icc a b,
      |f x-f y-f' y*(x-y)|≤ε*|x-y|+C*(x-y)^2 := by
  obtain ⟨δ,hδ,hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hC.continuousOn) ε hε
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (K:=Icc a b) hC.norm.continuousOn
  let R := max M 0
  have hR : 0≤R := le_max_right _ _
  refine ⟨2*R/δ,by positivity,?_⟩
  intro x hx y hy
  let G (z : ℝ) := f z-f' y*z
  let F (z : ℝ) := f' z-f' y
  have hd (z : ℝ) : HasDerivAt G (F z) z := by
    have hLin : HasDerivAt (fun u : ℝ=>f' y*u) (f' y) z := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id z).const_mul (f' y)
    exact (hD z).sub hLin
  have hEq : G x-G y=f x-f y-f' y*(x-y) := by unfold G; ring
  rw [←hEq]
  have hSeg : uIcc y x ⊆ Icc a b := uIcc_subset_Icc hy hx
  have hs : Convex ℝ (uIcc y x) := convex_Icc _ _
  have hBasic (r : ℝ) (hr : ∀z∈uIcc y x,‖F z‖≤r) :
      |G x-G y|≤r*|x-y| := by
    simpa only [Real.norm_eq_abs] using
      (hs.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z _=>(hd z).hasDerivWithinAt)
        hr (left_mem_uIcc : y∈uIcc y x) (right_mem_uIcc : x∈uIcc y x))
  by_cases hh : |x-y|<δ
  · have hLocal (z : ℝ) (hz : z∈uIcc y x) : ‖F z‖≤ε := by
      have hz' : |z-y|≤|x-y| := by
        by_cases hxy : y≤x
        · rw [uIcc_of_le hxy] at hz
          rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr hxy)]
          linarith only [hz.2]
        · have hxy' := le_of_not_ge hxy
          rw [uIcc_of_ge hxy'] at hz
          rw [abs_of_nonpos (sub_nonpos.mpr hz.2),abs_of_nonpos (sub_nonpos.mpr hxy')]
          linarith only [hz.1]
      have hdist : dist z y<δ := by rw [Real.dist_eq];exact hz'.trans_lt hh
      have hu := (hUC z (hSeg hz) y hy hdist).le
      simpa only [F,Real.dist_eq,Real.norm_eq_abs] using hu
    exact (hBasic ε hLocal).trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (by positivity) hδ.le) (sq_nonneg _)))
  · have hSup (z : ℝ) (hz : z∈Icc a b) : ‖f' z‖≤R :=
      (hM ⟨z,hz,rfl⟩).trans (le_max_left _ _)
    have hGlobal (z : ℝ) (hz : z∈uIcc y x) : ‖F z‖≤2*R := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hSup z (hSeg hz)) (hSup y hy))
    have hδx : δ≤|x-y| := le_of_not_gt hh
    calc
      _ ≤ (2*R)*|x-y| := hBasic _ hGlobal
      _ ≤ (2*R/δ)*(x-y)^2 := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hδ,←sq_abs]
        nlinarith only [mul_nonneg (mul_nonneg (show (0:ℝ)≤2 by norm_num) hR)
          (mul_nonneg (abs_nonneg (x-y)) (sub_nonneg.mpr hδx))]
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hε.le (abs_nonneg _))

end TFIMCKG
