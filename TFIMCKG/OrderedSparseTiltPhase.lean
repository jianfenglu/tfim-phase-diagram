module
public import TFIMCKG.OrderedSparseTiltMesh

/-! Infinite-volume plus/minus moments for an actual finite set of
line columns. The free phase enters only through its unnormalized
half-plus/half-minus limit, not a conjectural tilted Gibbs state. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval

variable {Ω : Type*} [MeasurableSpace Ω]

def orderedSparseColumnTilt (z : ℕ → Ω → ℝ) (t : ℝ)
    (k : ℕ) (pos : Fin k → ℕ) (a : Ω) : ℝ :=
  Real.exp (t * ∑ i, z (pos i) a)

theorem orderedSparseColumnTilt_measurable (z : ℕ → Ω → ℝ) (hz : ∀ i, Measurable (z i))
    (t : ℝ) (k : ℕ) (pos : Fin k → ℕ) :
    Measurable (orderedSparseColumnTilt z t k pos) := by
  unfold orderedSparseColumnTilt
  exact Real.measurable_exp.comp ((Finset.measurable_sum _ (fun i _ => hz (pos i))).const_mul t)

theorem orderedSparseColumnTilt_mem_Icc (z : ℕ → Ω → ℝ) (hz : ∀ i a, |z i a|≤1)
    (t : ℝ) (k : ℕ) (pos : Fin k → ℕ) (a : Ω) :
    orderedSparseColumnTilt z t k pos a ∈
      Set.Icc (Real.exp (-(|t| *(k:ℝ)))) (Real.exp (|t| *(k:ℝ))) := by
  have hb : |∑ i, z (pos i) a| ≤ (k:ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
        (fun i _ => hz (pos i) a)))
  have hp : |t * ∑ i, z (pos i) a| ≤ |t| *(k:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg t)
  unfold orderedSparseColumnTilt
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp hp).1, Real.exp_le_exp.mpr (abs_le.mp hp).2⟩

theorem orderedSparseColumnTilt_moments (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : ℕ → Ω → ℝ) (hz : ∀ i, Measurable (z i)) (hb : ∀ i a, |z i a|≤1)
    (X : Ω → ℝ) (hX : Measurable X) (hXb : ∀ a, |X a|≤1)
    (t : ℝ) (k : ℕ) (pos : Fin k → ℕ) :
    let W := orderedSparseColumnTilt z t k pos
    0 < (∫ a, W a ∂μ) ∧ |∫ a, X a*W a ∂μ| ≤ ∫ a, W a ∂μ := by
  let W := orderedSparseColumnTilt z t k pos
  let e := Real.exp (|t| *(k:ℝ))
  have hWm := orderedSparseColumnTilt_measurable z hz t k pos
  have hW (a : Ω) := orderedSparseColumnTilt_mem_Icc z hb t k pos a
  have hp (a : Ω) : 0 < W a := (Real.exp_pos _).trans_le (hW a).1
  have hwInt : Integrable W μ := (integrable_const e).mono' hWm.aestronglyMeasurable
    (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs,abs_of_pos (hp a)]
      exact (hW a).2)
  have hXWb (a : Ω) : |X a*W a|≤W a := by
    rw [abs_mul,abs_of_pos (hp a)]
    exact mul_le_of_le_one_left (hp a).le (hXb a)
  have hXWInt : Integrable (fun a => X a*W a) μ :=
    (integrable_const e).mono' (hX.mul hWm).aestronglyMeasurable
      (ae_of_all _ fun a => by
        rw [Real.norm_eq_abs]
        exact (hXWb a).trans (hW a).2)
  change 0 < (∫ a, W a ∂μ) ∧ |∫ a, X a * W a ∂μ| ≤ _
  constructor
  · have h := integral_mono_ae (integrable_const (Real.exp (-(|t| *(k:ℝ))))) hwInt
      (ae_of_all _ fun a => (hW a).1)
    exact (Real.exp_pos _).trans_le (by simpa using h)
  · exact abs_le.mpr ⟨by
      rw [← integral_neg]
      exact integral_mono_ae hwInt.neg hXWInt
        (ae_of_all _ fun a => (abs_le.mp (hXWb a)).1),
      integral_mono_ae hXWInt hwInt (ae_of_all _ fun a => (abs_le.mp (hXWb a)).2)⟩

/-- Positive one-site limits, actual phase-mixture moments, and the
un-tilted finite volume moment convergence imply the whole-line
comparison. No convergence of the normalized tilted states is assumed. -/
theorem tendsto_orderedLineResponse_of_untilted_phase_moments
    (d : ℕ→ℝ) (hd : ∀ R,0≤d R)
    (wp wm : ℝ) (hw : 0<wm) (hwp : wm<wp)
    (zp zm ap am : ℕ→ℕ→ℝ)
    (hP : ∀ k l,0<zp k l ∧ |ap k l|≤zp k l)
    (hM : ∀ k l,0<zm k l ∧ |am k l|≤zm k l)
    (hsepP : ∀ k,Tendsto (zp k) atTop (𝓝 (wp^k)))
    (hsepM : ∀ k,Tendsto (zm k) atTop (𝓝 (wm^k)))
    (pZ fZ pA fA : ℕ→ℕ→ℕ→ℝ)
    (hpZ : ∀ k l,Tendsto (pZ k l) atTop (𝓝 (zp k l)))
    (hpA : ∀ k l,Tendsto (pA k l) atTop (𝓝 (ap k l)))
    (hfZ : ∀ k l,Tendsto (fZ k l) atTop (𝓝 ((zp k l+zm k l)/2)))
    (hfA : ∀ k l,Tendsto (fA k l) atTop (𝓝 ((ap k l+am k l)/2)))
    (hGHS : ∀ k l,∀ᶠ R in atTop,d R≤pA k l R/pZ k l R-fA k l R/fZ k l R) :
    Tendsto d atTop (𝓝 0) := by
  apply tendsto_orderedLineResponse_of_tilt_suppliers d hd wp wm hw hwp zp zm ap am
    (fun k l => (hP k l).1) (fun k l => (hM k l).1) (fun k l => (hP k l).2)
    (fun k l => (hM k l).2) hsepP hsepM
    (fun k l R => pA k l R / pZ k l R) (fun k l R => fA k l R / fZ k l R) hGHS
  · intro k l
    exact (hpA k l).div (hpZ k l) (hP k l).1.ne'
  · intro k l
    have h₀ : 0 < (zp k l + zm k l) / 2 := by
      exact div_pos (add_pos (hP k l).1 (hM k l).1) (by norm_num)
    have H : Tendsto (fun R => fA k l R / fZ k l R) atTop
        (𝓝 (((ap k l+am k l)/2)/((zp k l+zm k l)/2))) :=
      (hfA k l).div (hfZ k l) h₀.ne'
    rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)] at H
    exact H

end TFIMCKG
