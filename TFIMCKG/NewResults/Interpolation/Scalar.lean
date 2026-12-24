module

public import TFIMCKG.Gaussian
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The compact frequency truncation in Appendix L.2.2 (p. 156, L5774–5777),
before clock averaging. Fourier inversion gives unit mass for the undamped kernel.
After Gaussian damping the mass tends to one, so exact normalization costs at most
a factor of two for all sufficiently large dilations. -/

noncomputable section
namespace TFIMCKG

open MeasureTheory Filter
open scoped FourierTransform SchwartzMap Topology ContDiff

/-- Inversion at zero makes the Fourier transform of a plateau bump have mass one. -/
private theorem shortRoot_mark_bump :
    ∃ g : 𝓢(ℝ, ℂ), HasCompactSupport g ∧ (∫ x : ℝ, (𝓕 g) x) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ b) := Complex.ofRealCLM.contDiff.comp b.contDiff
  let g := hc.toSchwartzMap hd
  refine ⟨g, hc, ?_⟩
  calc
    _ = (𝓕⁻ (𝓕 g)) 0 := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        one_smul]
    _ = g 0 := by rw [FourierTransform.fourierInv_fourier_eq]
    _ = 1 := by
      change (b 0 : ℂ) = 1
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]

/-- After rescaling the time variable, the Gaussian damping tends to one. -/
private theorem shortRoot_mark_mass_tendsto (G : 𝓢(ℝ, ℂ)) (hG : (∫ x, G x) = 1) :
    Tendsto (fun U : ℝ => ∫ x : ℝ, (Real.exp (-((x / U) ^ 2)) : ℂ) * G x)
      atTop (𝓝 1) := by
  rw [← hG]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖G x‖)
    ?_ ?_ G.integrable.norm ?_
  · exact Eventually.of_forall fun U =>
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul G.continuous).aestronglyMeasurable
  · refine Eventually.of_forall fun U => Eventually.of_forall fun x => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (sq_nonneg _)))
  · refine Eventually.of_forall fun x => ?_
    have hx : Tendsto (fun U : ℝ => x / U) atTop (𝓝 0) := tendsto_id.const_div_atTop x
    simpa using (((hx.pow 2).neg.rexp.ofReal).mul_const (G x))

private def shortRootMarkKernel (G : 𝓢(ℝ, ℂ)) (U : ℝ) (c : ℂ) (t : ℝ) : ℂ :=
  c * U * ((Real.exp (-(t ^ 2)) : ℂ) * G (U * t))

private theorem shortRoot_mark_continuous (G : 𝓢(ℝ, ℂ)) (U : ℝ) (c : ℂ) :
    Continuous (shortRootMarkKernel G U c) := by
  unfold shortRootMarkKernel
  exact continuous_const.mul
    ((Complex.continuous_ofReal.comp (by fun_prop)).mul (G.continuous.comp (by fun_prop)))

private theorem shortRoot_mark_mass (G : 𝓢(ℝ, ℂ)) {U : ℝ} (hU : 0 < U) (c : ℂ) :
    (∫ t, shortRootMarkKernel G U c t) =
      c * ∫ x : ℝ, (Real.exp (-((x / U) ^ 2)) : ℂ) * G x := by
  let f (x : ℝ) := (Real.exp (-((x / U) ^ 2)) : ℂ) * G x
  calc
    _ = c * U * ∫ t : ℝ, f (U * t) := by
      rw [← integral_const_mul]
      simp only [shortRootMarkKernel, f, mul_div_cancel_left₀ _ hU.ne']
    _ = _ := by
      rw [Measure.integral_comp_mul_left f, abs_of_pos (inv_pos.mpr hU), Complex.real_smul,
        Complex.ofReal_inv, ← mul_assoc, mul_assoc c,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hU.ne'), mul_one]

/-- Completing the square absorbs the exponential weight uniformly in the dilation. -/
private theorem shortRoot_mark_weight_le (G : 𝓢(ℝ, ℂ)) {U : ℝ} (hU : 0 < U)
    {c : ℂ} (hc : ‖c‖ ≤ 2) (t : ℝ) :
    ‖shortRootMarkKernel G U c t‖ * Real.exp (Real.pi * |t|) ≤
      2 * Real.exp (Real.pi ^ 2 / 4) * U * ‖G (U * t)‖ := by
  have hsq : -(t ^ 2) + Real.pi * |t| ≤ Real.pi ^ 2 / 4 := by
    nlinarith only [sq_nonneg (|t| - Real.pi / 2), sq_abs t]
  simp only [shortRootMarkKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hU.le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ = ‖c‖ * Real.exp (-(t ^ 2) + Real.pi * |t|) * U * ‖G (U * t)‖ := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by gcongr

private theorem shortRoot_mark_estimates (G : 𝓢(ℝ, ℂ)) {U : ℝ} (hU : 0 < U)
    {c : ℂ} (hc : ‖c‖ ≤ 2) :
    let k := shortRootMarkKernel G U c
    Integrable k ∧
    (Integrable fun t => ‖k t‖ * Real.exp (Real.pi * |t|)) ∧
    (Integrable fun t => ‖k t‖ * |t| * Real.exp (Real.pi * |t|)) ∧
    (∫ t, ‖k t‖ * |t| * Real.exp (Real.pi * |t|)) ≤
      (2 * Real.exp (Real.pi ^ 2 / 4) * ∫ x : ℝ, |x| * ‖G x‖) / U := by
  intro k
  let C := 2 * Real.exp (Real.pi ^ 2 / 4)
  let f (x : ℝ) := |x| * ‖G x‖
  have hf : Integrable f := by
    simpa only [f, pow_one, Real.norm_eq_abs] using G.integrable_pow_mul volume 1
  have hk : Continuous k := shortRoot_mark_continuous G U c
  have hwt : Integrable fun t => ‖k t‖ * Real.exp (Real.pi * |t|) := by
    refine ((G.integrable.norm.comp_mul_left' hU.ne').const_mul (C * U)).mono'
      (hk.norm.mul (by fun_prop)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact shortRoot_mark_weight_le G hU hc t
  have hki : Integrable k := by
    refine hwt.mono' hk.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))
  have hmoment (t : ℝ) :
      ‖k t‖ * |t| * Real.exp (Real.pi * |t|) ≤ C * f (U * t) := by
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (shortRoot_mark_weight_le G hU hc t)
      (abs_nonneg t)).trans_eq ?_
    simp only [C, f, abs_mul, abs_of_pos hU]
    ring
  have hbound := (hf.comp_mul_left' hU.ne').const_mul C
  have hmi : Integrable fun t => ‖k t‖ * |t| * Real.exp (Real.pi * |t|) := by
    refine hbound.mono' ((hk.norm.mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hmoment t
  refine ⟨hki, hwt, hmi, (integral_mono hmi hbound hmoment).trans_eq ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_left f,
    abs_of_pos (inv_pos.mpr hU), smul_eq_mul]
  change C * (U⁻¹ * ∫ x, f x) = (C * ∫ x, f x) / U
  ring

/-- The real Fourier transform uses cycles, while a Gaussian jump uses angular frequency.
The dilation by `2πU` accounts for both changes of scale. -/
private theorem shortRoot_mark_representation (g : 𝓢(ℝ, ℂ)) (hg : HasCompactSupport g)
    {U : ℝ} (hU : 0 < U) (c : ℂ) :
    ∃ b : ℝ → ℂ, Continuous b ∧ HasCompactSupport b ∧
      ∀ t : ℝ, shortRootMarkKernel (𝓕 g) U c t = ∫ z : ℝ, b z *
        ((gaussianNormalization : ℂ) * Complex.exp (-((t : ℂ)^2) -
          Complex.I * (z : ℂ) * (t : ℂ))) := by
  let a := 2 * Real.pi * U
  have ha : 0 < a := by unfold a; positivity
  have hn : 0 < gaussianNormalization := by
    unfold gaussianNormalization
    exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity)
  let d : ℂ := c * U / (a * gaussianNormalization : ℂ)
  have hd : d * (a * gaussianNormalization : ℂ) = c * U :=
    div_mul_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
      (Complex.ofReal_ne_zero.mpr hn.ne'))
  let b (z : ℝ) := d * g (z / a)
  refine ⟨b, continuous_const.mul (g.continuous.comp (by fun_prop)), ?_, ?_⟩
  · have hs : HasCompactSupport (fun z : ℝ => g (z / a)) := by
      simp only [div_eq_mul_inv]
      exact hg.comp_homeomorph (Homeomorph.mulRight₀ a⁻¹ (inv_ne_zero ha.ne'))
    exact hs.comp_left (g := fun y => d * y) (mul_zero _)
  intro t
  let j (z : ℝ) := b z * ((gaussianNormalization : ℂ) *
    Complex.exp (-((t : ℂ)^2) - Complex.I * (z : ℂ) * (t : ℂ)))
  let f (v : ℝ) := Complex.exp (↑(-2 * Real.pi * v * (U * t)) * Complex.I) • g v
  have hF : (𝓕 g) (U * t) = ∫ v, f v := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  have hj (v : ℝ) : j (a * v) =
      d * (gaussianNormalization : ℂ) * (Real.exp (-(t ^ 2)) : ℂ) * f v := by
    have hphase : -((t : ℂ)^2) - Complex.I * (↑(a * v) : ℂ) * (t : ℂ) =
        ↑(-(t ^ 2)) + ↑(-2 * Real.pi * v * (U * t)) * Complex.I := by
      unfold a
      push_cast
      ring
    simp only [j, b, mul_div_cancel_left₀ _ ha.ne', hphase, Complex.exp_add,
      ← Complex.ofReal_exp, f, smul_eq_mul]
    ring
  calc
    _ = (a : ℂ) * ∫ v : ℝ, j (a * v) := by
      simp_rw [hj]
      rw [integral_const_mul, shortRootMarkKernel, hF, ← hd]
      ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left j, abs_of_pos (inv_pos.mpr ha), Complex.real_smul,
        Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'),
        one_mul]

/-- A compactly supported frequency weight for the Gaussian jump, normalized to unit
mass in time and with arbitrarily small exponentially weighted first absolute moment. -/
public theorem shortRoot_scalar_mark {δ : ℝ} (hδ : 0 < δ) :
    ∃ (b k : ℝ → ℂ), Continuous b ∧ HasCompactSupport b ∧ Continuous k ∧
      Integrable k ∧ (∫ t, k t) = 1 ∧
      (Integrable fun t => ‖k t‖ * Real.exp (Real.pi * |t|)) ∧
      (Integrable fun t => ‖k t‖ * |t| * Real.exp (Real.pi * |t|)) ∧
      (∫ t, ‖k t‖ * |t| * Real.exp (Real.pi * |t|)) ≤ δ ∧
      ∀ t : ℝ, k t = ∫ z : ℝ, b z * ((gaussianNormalization : ℂ) *
        Complex.exp (-((t : ℂ)^2) - Complex.I * (z : ℂ) * (t : ℂ))) := by
  obtain ⟨g, hg, hG⟩ := shortRoot_mark_bump
  let G := 𝓕 g
  let mass (U : ℝ) := ∫ x : ℝ, (Real.exp (-((x / U) ^ 2)) : ℂ) * G x
  let M := 2 * Real.exp (Real.pi ^ 2 / 4) * ∫ x : ℝ, |x| * ‖G x‖
  have hm : ∀ᶠ U in atTop, 1 / 2 < ‖mass U‖ :=
    (shortRoot_mark_mass_tendsto G hG).norm.eventually (lt_mem_nhds (by norm_num))
  have hsmall : ∀ᶠ U : ℝ in atTop, M / U < δ :=
    (tendsto_id.const_div_atTop M).eventually (gt_mem_nhds hδ)
  obtain ⟨U, hU, hmass, hδU⟩ := ((eventually_gt_atTop 0).and (hm.and hsmall)).exists
  have hpos : 0 < ‖mass U‖ := lt_trans (by norm_num) hmass
  have hc : ‖(mass U)⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ hpos]
    linarith only [hmass]
  obtain ⟨b, hb, hs, hrepr⟩ := shortRoot_mark_representation g hg hU (mass U)⁻¹
  obtain ⟨hk, hwt, hmi, hmom⟩ := shortRoot_mark_estimates G hU hc
  refine ⟨b, shortRootMarkKernel G U (mass U)⁻¹, hb, hs, shortRoot_mark_continuous _ _ _,
    hk, ?_, hwt, hmi, hmom.trans hδU.le, hrepr⟩
  rw [shortRoot_mark_mass G hU]
  exact inv_mul_cancel₀ (norm_pos_iff.mp hpos)

end TFIMCKG
