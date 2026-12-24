module
public import TFIMCKG.ExteriorClockMatrix
public import TFIMCKG.ExteriorTruncatedWordEnergy

/-! Compose the actual weighted gradient, strip lemma and local averaging
for a product of distinct truncated onsite proposals. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

theorem exterior_clock_interval_mono (Q A : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (r : FaithfulDensityMatrix n) (t : ℝ) {w : ℝ} (hw : w≤1) :
    (∫ v in Icc (-w) w,
      cutHSNorm (exteriorContourSignal Q A r ((v+t:ℝ):ℂ)-exteriorContourSignal Q A r v)^2) ≤
    (∫ v in Icc (-1:ℝ) 1,
      cutHSNorm (exteriorContourSignal Q A r ((v+t:ℝ):ℂ)-exteriorContourSignal Q A r v)^2) := by
  have hc : Continuous (fun v : ℝ=>exteriorContourSignal Q A r ((v+t:ℝ):ℂ)-exteriorContourSignal Q A r v) := by
    simp_rw [exterior_contour_finite_exponential hQ A r]
    fun_prop
  apply setIntegral_mono_set
  · exact ((exterior_cutHSNorm_continuous.comp hc).pow 2).continuousOn.integrableOn_compact isCompact_Icc
  · exact ae_of_all _ fun _ => sq_nonneg _
  · exact Filter.Eventually.of_forall (by intro v hv; exact ⟨(neg_le_neg hw).trans hv.1,hv.2.trans hw⟩)

theorem exterior_truncatedWord_modular_mismatch {Q X : Matrix n n ℂ} (hQ : Q.IsHermitian)
    {m : ℕ} (p : ι→Matrix n n ℂ) (u : Fin m ↪ ι) (r : FaithfulDensityMatrix n)
    (t : ℝ) {W c w e : ℝ} (hW : 0≤W) (hc : 1≤c) (hw : 0<w) (hw₁ : w≤1) (he : 0≤e)
    (hn : ∀ j,‖exteriorTruncatedProposal Q (p (u j)) W‖≤c ∧
      ‖exteriorImaginaryHalf Q (exteriorTruncatedProposal Q (p (u j)) W)‖≤c)
    (happrox : let A := (List.ofFn fun j => exteriorTruncatedProposal Q (p (u j)) W).prod
      ∀v∈Icc (-w) w,‖heisenbergTime Q A v-X‖≤e) :
    let d := c^(2*m)*(m:ℝ)*(|(2*Real.pi*gaussianNormalization)⁻¹| *
      (Real.sqrt (2*W)*Real.exp ((W+1)^2/4)))^2
    cutHSNorm ((heisenbergTime Q X t-heisenbergTime (matrixLog r.matrix r.posDef) X (-t))*CFC.sqrt r.matrix)
      ≤2*e+Real.sqrt ((exteriorClockStripConstant t)^2*d*
        gaussianParentForm Q p (CFC.sqrt r.matrix)/(2*w)) := by
  intro d
  let A := (List.ofFn fun j => exteriorTruncatedProposal Q (p (u j)) W).prod
  have hd : 0≤d := by dsimp [d]; positivity
  have hR : 0≤(exteriorClockStripConstant t)^2*d*gaussianParentForm Q p (CFC.sqrt r.matrix) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hd) (gaussianParentForm_nonneg ..)
  refine exterior_mismatch_local_clock_extraction Q X A hQ r t hw he hR happrox ?_
  have h := (exterior_clock_interval_mono Q A hQ r t hw₁).trans (exterior_actual_contour_strip_sq Q A hQ r t)
  apply h.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (exterior_truncatedWord_time_energy hQ p u r hW hc hn) (sq_nonneg _)

end TFIMCKG
