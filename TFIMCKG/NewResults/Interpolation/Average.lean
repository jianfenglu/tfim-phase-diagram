module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Integral

/-! Averaging the Fourier kernel over a real clock interval, Appendix L.2.2,
p. 156, L5774–5777. -/

public section
namespace TFIMCKG

open MeasureTheory

private theorem shortRoot_translate_integrable {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {f : ℝ → E} (h : ℝ) (hf : Continuous f) (hi : Integrable f) :
    Integrable (fun p : ℝ × ℝ => f (p.1 - p.2))
      (volume.prod (volume.restrict (Set.Icc (-h) h))) := by
  apply (integrable_prod_iff' (hf.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun x => hi.comp_sub_right x, ?_⟩
  change IntegrableOn (fun x => ∫ t, ‖f (t - x)‖) (Set.Icc (-h) h)
  simp only [integral_sub_right_eq_self (‖f ·‖)]
  exact continuous_const.integrableOn_Icc

/-- Joint integrability for swapping the real clock and the Fourier time integrals. -/
theorem shortRoot_average_integrable {k₀ : ℝ → ℂ} (h : ℝ) (hk : Continuous k₀)
    (hi : Integrable k₀) :
    Integrable (fun p : ℝ × ℝ => k₀ (p.1 - p.2))
      (volume.prod (volume.restrict (Set.Icc (-h) h))) :=
  shortRoot_translate_integrable h hk hi

private theorem shortRoot_average_mass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {h : ℝ} (hh : 0 < h)
    (hi : Integrable (fun p : ℝ × ℝ => f (p.1 - p.2))
      (volume.prod (volume.restrict (Set.Icc (-h) h)))) :
    (∫ t, (2*h)⁻¹ • (∫ x in Set.Icc (-h) h, f (t - x))) = ∫ t, f t := by
  have hp : 0 < 2 * h := by positivity
  rw [integral_smul, integral_integral_swap (f := fun t x => f (t - x)) hi]
  simp only [integral_sub_right_eq_self f, setIntegral_const, Real.volume_real_Icc,
    sub_neg_eq_add, ← two_mul, max_eq_left hp.le, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

/-- The translated first moment is bounded by a sum of the original first
moment and the clock radius times the mass, both with exponential weight. -/
private theorem shortRoot_average_weight {h s : ℝ} (hs : 2*s ≤ 1) (hh : h ≤ 1)
    (t x : ℝ) (hx : x ∈ Set.Icc (-h) h) (a : ℝ) (ha : 0 ≤ a) :
    a * |t| * Real.exp (2 * Real.pi * s * |t|) ≤
      Real.exp Real.pi * (a * |t - x| * Real.exp (Real.pi * |t - x|) +
        h * (a * Real.exp (Real.pi * |t - x|))) := by
  have ht : |t| ≤ |t - x| + h := by
    have ht' := abs_sub_le t x 0
    rw [sub_zero, sub_zero] at ht'
    exact ht'.trans (add_le_add le_rfl (abs_le.mpr hx))
  have hc : 2 * Real.pi * s ≤ Real.pi := by
    rw [mul_right_comm]
    exact mul_le_of_le_one_left Real.pi_pos.le hs
  have he : 2 * Real.pi * s * |t| ≤ Real.pi * |t - x| + Real.pi := calc
    _ ≤ Real.pi * |t| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ ≤ Real.pi * (|t - x| + 1) :=
      mul_le_mul_of_nonneg_left (ht.trans (add_le_add le_rfl hh)) Real.pi_pos.le
    _ = _ := by rw [mul_add, mul_one]
  calc
    _ ≤ a * (|t - x| + h) * Real.exp (Real.pi * |t - x| + Real.pi) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht ha) (Real.exp_le_exp.mpr he)
        (Real.exp_pos _).le (mul_nonneg ha ((abs_nonneg t).trans ht))
    _ = _ := by rw [Real.exp_add]; ring

private theorem shortRoot_average_dominated {s h : ℝ} (hh : 0 < h)
    {k₀ : ℝ → ℂ} (hk : Continuous k₀) (hi : Integrable k₀)
    {g : ℝ → ℝ} (hg : Continuous g) (hgi : Integrable g)
    (hbound : ∀ t x : ℝ, x ∈ Set.Icc (-h) h →
      ‖k₀ (t - x)‖ * |t| * Real.exp (2 * Real.pi * s * |t|) ≤ g (t - x)) :
    let k := fun t => (2*h)⁻¹ • (∫ x in Set.Icc (-h) h, k₀ (t - x))
    let w := fun t => ‖k t‖ * |t| * Real.exp (2 * Real.pi * s * |t|)
    Integrable w ∧ (∫ t, w t) ≤ ∫ t, g t := by
  intro k w
  let G := fun t => (2*h)⁻¹ • (∫ x in Set.Icc (-h) h, g (t - x))
  have hf := shortRoot_translate_integrable h hg hgi
  have hG : Integrable G := hf.integral_prod_left.smul (2*h)⁻¹
  have hki : Integrable k := (shortRoot_average_integrable h hk hi).integral_prod_left.smul (2*h)⁻¹
  have hw : AEStronglyMeasurable w volume := by
    have h₁ : Continuous (fun t : ℝ => |t|) := continuous_id.abs
    have h₂ : Continuous (fun t : ℝ => Real.exp (2 * Real.pi * s * |t|)) := by fun_prop
    exact (hki.norm.aestronglyMeasurable.mul h₁.aestronglyMeasurable).mul h₂.aestronglyMeasurable
  have hle (t : ℝ) : w t ≤ G t := by
    have hr : 0 ≤ (2*h)⁻¹ := by positivity
    unfold w k G
    rw [norm_smul, Real.norm_of_nonneg hr, smul_eq_mul, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hr
    apply (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _)
      (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)).trans
    rw [← integral_mul_const]
    apply setIntegral_mono_on _ _ measurableSet_Icc
    · intro x hx
      rw [← mul_assoc]
      exact hbound t x hx
    · exact ((hk.comp (continuous_const.sub continuous_id)).norm.mul continuous_const).integrableOn_Icc
    · exact (hg.comp (continuous_const.sub continuous_id)).integrableOn_Icc
  have hwi : Integrable w := by
    apply hG.mono' hw
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ w t by unfold w; positivity)]
    exact hle t
  exact ⟨hwi, (integral_mono hwi hG hle).trans_eq (shortRoot_average_mass hh hf)⟩

/-- A sufficiently short uniform clock average preserves normalization and
has weighted first moment at most `δ`. The radius depends only on the given
kernel and the desired error. -/
theorem shortRoot_average_filter {δ s : ℝ} (hδ : 0 < δ) (hs : 2*s ≤ 1)
    {k₀ : ℝ → ℂ} (hk : Continuous k₀) (hi : Integrable k₀) (hm : (∫ t, k₀ t) = 1)
    (h₀ : Integrable fun t => ‖k₀ t‖ * Real.exp (Real.pi * |t|))
    (h₁ : Integrable fun t => ‖k₀ t‖ * |t| * Real.exp (Real.pi * |t|))
    (hsmall : (∫ t, ‖k₀ t‖ * |t| * Real.exp (Real.pi * |t|)) ≤ δ / (2 * Real.exp Real.pi)) :
    ∃ (h : ℝ) (k : ℝ → ℂ), 0 < h ∧ h ≤ 1 ∧ Integrable k ∧ (∫ t, k t) = 1 ∧
      (Integrable fun t => ‖k t‖ * |t| * Real.exp (2 * Real.pi * s * |t|)) ∧
      (∫ t, ‖k t‖ * |t| * Real.exp (2 * Real.pi * s * |t|)) ≤ δ ∧
      ∀ t : ℝ, k t = (2*h)⁻¹ • (∫ x in Set.Icc (-h) h, k₀ (t - x)) := by
  let M := ∫ t, ‖k₀ t‖ * Real.exp (Real.pi * |t|)
  let ε := δ / (2 * Real.exp Real.pi)
  let h := min 1 (ε / (M + 1))
  have hM : 0 ≤ M := integral_nonneg fun _ => by positivity
  have hε : 0 < ε := by unfold ε; positivity
  have hh : 0 < h := by unfold h; positivity
  have hh₁ : h ≤ 1 := min_le_left _ _
  have hhM : h * M ≤ ε := calc
    _ ≤ h * (M + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hh.le
    _ ≤ ε := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_right _ _)
  let g := fun t => Real.exp Real.pi * (‖k₀ t‖ * |t| * Real.exp (Real.pi * |t|) +
    h * (‖k₀ t‖ * Real.exp (Real.pi * |t|)))
  have hg : Continuous g := by unfold g; fun_prop
  have hgi : Integrable g := (h₁.add (h₀.const_mul h)).const_mul _
  have hgδ : (∫ t, g t) ≤ δ := by
    unfold g
    rw [integral_const_mul, integral_add h₁ (h₀.const_mul h), integral_const_mul]
    calc
      _ ≤ Real.exp Real.pi * (ε + ε) :=
        mul_le_mul_of_nonneg_left (add_le_add hsmall hhM) (Real.exp_pos _).le
      _ = δ := by unfold ε; field_simp; ring
  have ht := shortRoot_average_integrable h hk hi
  obtain ⟨hwi, hw⟩ := shortRoot_average_dominated (s := s) hh hk hi hg hgi
    (fun t x hx => shortRoot_average_weight hs hh₁ t x hx _ (norm_nonneg _))
  exact ⟨h, _, hh, hh₁, ht.integral_prod_left.smul (2*h)⁻¹,
    (shortRoot_average_mass hh ht).trans hm, hwi, hw.trans hgδ, fun _ => rfl⟩

end TFIMCKG
