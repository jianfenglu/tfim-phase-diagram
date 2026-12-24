module

public import TFIMCKG.OrderedPoissonPinnedLimit
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The analytic core of the ordered line-field argument. The source's
infinite-volume equilibrium facts are explicit inputs: a free phase
decomposition into the two pure phases, convergence under each finite
tilt, GHS comparison with the whole line, and factorization of
well-separated pure-phase tilts. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Topology Interval

/-- The difference of the plus expectation and the half-plus/half-minus
mixture after a *common* finite tilt. Both reweighting normalizers are
retained and the minus probability is updated by the tilt. -/
theorem orderedTilt_plus_sub_mixture_le (ap am zp zm : ℝ) (hp : 0 < zp) (hm : 0 < zm)
    (hap : |ap| ≤ zp) (ham : |am| ≤ zm) :
    ap/zp - (ap+am)/(zp+zm) ≤ 2*(zm/zp) := by
  have hsum : 0 < zp+zm := add_pos hp hm
  have hid : ap/zp - (ap+am)/(zp+zm) = (zm/(zp+zm))*(ap/zp-am/zm) := by
    field_simp
    ring
  have h₁ : ap/zp ≤ 1 := (div_le_one hp).mpr ((le_abs_self ap).trans hap)
  have h₂ : -1 ≤ am/zm := (le_div_iff₀ hm).mpr (by linarith [neg_abs_le am])
  have h₃ : zm/(zp+zm) ≤ zm/zp := div_le_div_of_nonneg_left hm.le hp (by linarith)
  rw [hid]
  calc
    _ ≤ (zm/(zp+zm))*2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := by linarith

/-- An arbitrarily weak positive field separates the single-site phase
normalizers when the derivatives at zero are the two magnetizations. -/
theorem exists_ordered_tilt_pos_lt (wp wm : ℝ → ℝ) {m v : ℝ} (hm : 0 < m) (hv : 0 < v)
    (hp0 : wp 0 = 1) (hm0 : wm 0 = 1) (hp : HasDerivAt wp m 0) (hn : HasDerivAt wm (-m) 0) :
    ∃ t ∈ Set.Ioc 0 v, 0 < wm t ∧ wm t < wp t := by
  let f := fun t => wp t-wm t
  have hder : HasDerivAt f (m-(-m)) 0 := hp.sub hn
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hder).mono_left
    (nhdsWithin_mono 0 (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ by intro x hx; exact ne_of_gt hx))
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < slope f 0 t := hslope.eventually_const_lt (by linarith)
  have hnpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < wm t :=
    (hn.continuousAt.continuousWithinAt.tendsto).eventually_const_lt (by rw [hm0]; norm_num)
  have hI : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo 0 v := Ioo_mem_nhdsGT hv
  obtain ⟨t,hst,htm,ht⟩ := (hs.and (hnpos.and hI)).exists
  refine ⟨t,⟨ht.1,ht.2.le⟩,htm,?_⟩
  have hzero : f 0 = 0 := by simp [f,hp0,hm0]
  rw [slope_def_module,sub_zero,hzero,sub_zero,smul_eq_mul] at hst
  have hft : 0 < f t := pos_of_mul_pos_right hst (inv_nonneg.mpr ht.1.le)
  exact sub_pos.mp hft

/-- Conditional equilibrium reduction for the line response. At fixed
`k,l` the suppliers are the two pure-phase numerator/normalizer weights
of the actual finite tilt and the convergence to their reweighted
mixture. Sending the site separations `l` to infinity gives the
products of one-site weights, then `k` can be made large. No decay of
`d` is assumed. -/
theorem tendsto_orderedLineResponse_of_tilt_suppliers
    (d : ℕ → ℝ) (hd : ∀ R, 0 ≤ d R)
    (wplus wminus : ℝ) (hwminus : 0 < wminus) (hstrict : wminus < wplus)
    (zp zm ap am : ℕ → ℕ → ℝ)
    (hzp : ∀ k l, 0 < zp k l) (hzm : ∀ k l, 0 < zm k l)
    (hap : ∀ k l, |ap k l| ≤ zp k l) (ham : ∀ k l, |am k l| ≤ zm k l)
    (hplus : ∀ k, Tendsto (zp k) atTop (𝓝 (wplus^k)))
    (hminus : ∀ k, Tendsto (zm k) atTop (𝓝 (wminus^k)))
    (boxPlus boxFree : ℕ → ℕ → ℕ → ℝ)
    (hCompare : ∀ k l, ∀ᶠ R in atTop, d R ≤ boxPlus k l R-boxFree k l R)
    (hBoxPlus : ∀ k l, Tendsto (boxPlus k l) atTop (𝓝 (ap k l/zp k l)))
    (hBoxFree : ∀ k l, Tendsto (boxFree k l) atTop (𝓝 ((ap k l+am k l)/(zp k l+zm k l)))) :
    Tendsto d atTop (𝓝 0) := by
  have hwplus : 0 < wplus := hwminus.trans hstrict
  have hgeom : Tendsto (fun k : ℕ => 2*(wminus/wplus)^k) atTop (𝓝 (0:ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hwminus.le hwplus.le)
      ((div_lt_one hwplus).mpr hstrict)
    simpa using h.const_mul 2
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun R => ha.trans_le (hd R),?_⟩
  intro b hb
  obtain ⟨k,hk⟩ := (hgeom.eventually_lt_const hb).exists
  have hsep : Tendsto (fun l => 2*(zm k l/zp k l)) atTop (𝓝 (2*(wminus/wplus)^k)) := by
    have h := ((hminus k).div (hplus k) (pow_ne_zero _ hwplus.ne')).const_mul 2
    simpa only [← div_pow,Pi.div_apply] using h
  obtain ⟨l,hl⟩ := (hsep.eventually_lt_const hk).exists
  have hlim := (hBoxPlus k l).sub (hBoxFree k l)
  filter_upwards [hCompare k l,hlim.eventually_lt_const
    ((orderedTilt_plus_sub_mixture_le _ _ _ _ (hzp k l) (hzm k l) (hap k l) (ham k l)).trans_lt hl)]
    with R hR hR'
  exact hR.trans_lt hR'

/-- The integrated fee from the field removal proof. The point s=0
does not need a line-field limit; all positive s do. -/
theorem tendsto_orderedLineResponse_integral (u : ℝ) (hu : 0 ≤ u)
    (d : ℕ → ℝ → ℝ) (hm : ∀ R, Measurable (d R))
    (hb : ∀ R s, s ∈ Set.Ioc 0 u → |d R s| ≤ 2)
    (hpt : ∀ s ∈ Set.Ioc 0 u, Tendsto (fun R : ℕ => d R s) atTop (𝓝 0)) :
    Tendsto (fun R : ℕ => ∫ s in (0:ℝ)..u, d R s) atTop (𝓝 0) := by
  simp only [intervalIntegral.integral_of_le hu]
  let μ := volume.restrict (Set.Ioc (0:ℝ) u)
  have hdom : Integrable (fun _ : ℝ => (2:ℝ)) μ := integrable_const _
  have hbound (R : ℕ) : ∀ᵐ x ∂μ, ‖d R x‖ ≤ (2:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simpa only [Real.norm_eq_abs] using hb R s hs
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun R : ℕ => d R x) atTop (𝓝 ((fun _ : ℝ => (0:ℝ)) x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hpt s hs
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ))
    (Eventually.of_forall fun R => (hm R).aestronglyMeasurable)
    (Eventually.of_forall hbound) hdom hlim

/-- For a bounded local spin average, the phase normalizer derivative
is the actual magnetization. This works on any probability space,
including a continuum phase once its path law is supplied. -/
theorem hasDerivAt_orderedTiltNormalizer_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : Ω → ℝ) (hz : Measurable z) (hb : ∀ᵐ w ∂μ, |z w| ≤ 1) :
    HasDerivAt (fun t : ℝ => ∫ w, Real.exp (t*z w) ∂μ) (∫ w, z w ∂μ) 0 := by
  let F (t : ℝ) (w : Ω) := Real.exp (t*z w)
  let G (t : ℝ) (w : Ω) := Real.exp (t*z w)*z w
  let S := Set.Ioo (-1:ℝ) 1
  have hs : S ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hm : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall (fun t => (Real.measurable_exp.comp (hz.const_mul t)).aestronglyMeasurable)
  have hi : Integrable (F 0) μ := by simp [F]
  have hmG : AEStronglyMeasurable (G 0) μ := by simpa [G] using hz.aestronglyMeasurable
  have hbG : ∀ᵐ w ∂μ, ∀ t ∈ S, ‖G t w‖ ≤ Real.exp 1 := by
    filter_upwards [hb] with w hw t ht
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le,ht.2.le⟩
    have hprod : t*z w ≤ 1 := (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ht' (abs_nonneg _)).trans (by simpa only [one_mul] using hw))
    rw [Real.norm_eq_abs,show G t w = Real.exp (t*z w)*z w from rfl,
      abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le hw).trans (Real.exp_le_exp.mpr hprod)
  have hder : ∀ᵐ w ∂μ, ∀ t ∈ S, HasDerivAt (fun s => F s w) (G t w) t := by
    exact ae_of_all _ (fun w t _ => by
      simpa [F,G] using ((hasDerivAt_id t).mul_const (z w)).exp)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hm hi hmG hbG
    (integrable_const (μ := μ) (Real.exp 1)) hder).2
  simpa [F,G] using h

/-- Positive magnetization in one pure phase and its sign-reversed
counterpart already supply the strict local tilt separation. -/
theorem exists_ordered_tilt_separates_pure_measures {Ω : Type*} [MeasurableSpace Ω]
    (plus minus : Measure Ω) [IsProbabilityMeasure plus] [IsProbabilityMeasure minus]
    (z : Ω → ℝ) (hz : Measurable z)
    (hbp : ∀ᵐ w ∂plus, |z w| ≤ 1) (hbm : ∀ᵐ w ∂minus, |z w| ≤ 1)
    {m v : ℝ} (hm : 0 < m) (hv : 0 < v)
    (hmagp : (∫ w, z w ∂plus) = m) (hmagm : (∫ w, z w ∂minus) = -m) :
    ∃ t ∈ Set.Ioc 0 v, 0 < (∫ w, Real.exp (t*z w) ∂minus) ∧
      (∫ w, Real.exp (t*z w) ∂minus) < (∫ w, Real.exp (t*z w) ∂plus) := by
  apply exists_ordered_tilt_pos_lt _ _ hm hv
  · simp
  · simp
  · simpa only [hmagp] using hasDerivAt_orderedTiltNormalizer_zero plus z hz hbp
  · simpa only [hmagm] using hasDerivAt_orderedTiltNormalizer_zero minus z hz hbm

/-- After the local domain-comparison derivative estimate is integrated,
the endpoint fee (CR) can be absorbed into the exponential strip
bound using one fixed (R). The statement records the exact geometric
and thermodynamic inputs; it is not an assertion that either has been
constructed in the infinite-volume model. -/
theorem eventually_ordered_strip_field_removed (τ C : ℝ) (hτ : 0 < τ)
    (I : ℕ → ℝ) (hI : Tendsto I atTop (𝓝 0))
    (D Dpin : ℕ → ℝ) (hD : ∀ n, 0 < D n) (hDpin : ∀ n, 0 < Dpin n)
    (hPin : ∀ᶠ n : ℕ in atTop, Dpin n ≤ Real.exp (-3*τ*(n:ℝ)/4))
    (hLog : ∀ R : ℕ, ∀ᶠ n : ℕ in atTop,
      Real.log (D n) ≤ Real.log (Dpin n) + 2*(n:ℝ)*I R + C*(R:ℝ)) :
    ∀ᶠ n : ℕ in atTop, D n ≤ Real.exp (-τ*(n:ℝ)/4) := by
  obtain ⟨R,hR⟩ := (hI.eventually_lt_const (show 0 < τ/8 by positivity)).exists
  have hFee : ∀ᶠ n : ℕ in atTop, C*(R:ℝ) ≤ τ*(n:ℝ)/4 := by
    obtain ⟨N,hN⟩ := exists_nat_ge (4*C*(R:ℝ)/τ)
    refine eventually_atTop.2 ⟨N,fun n h => ?_⟩
    have hn : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
    have hmul := (div_le_iff₀ hτ).mp (hN.trans hn)
    nlinarith only [hmul]
  filter_upwards [hPin,hLog R,hFee] with n hpin hlog hfee
  have hl := Real.strictMonoOn_log.monotoneOn (hDpin n) (Real.exp_pos _) hpin
  rw [Real.log_exp] at hl
  have ht : 2*(n:ℝ)*I R ≤ (n:ℝ)*τ/4 := by
    have hmul := mul_le_mul_of_nonneg_left hR.le (show 0 ≤ 2*(n:ℝ) by positivity)
    linarith only [hmul]
  have hfinal : Real.log (D n) ≤ -τ*(n:ℝ)/4 := by linarith
  rw [← Real.exp_log (hD n)]
  exact Real.exp_le_exp.mpr hfinal

end TFIMCKG
