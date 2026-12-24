module
public import TFIMCKG.ExteriorThermalCutFactors

/-! Finite-volume continuity of literal Gaussian filters and of the
noncommuting Gibbs source screen without selecting eigenvectors. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set MeasureTheory
open scoped Interval Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
theorem exterior_orbit_perturbation_linear {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hR : R.IsHermitian) (A : Matrix n n ℂ) (t : ℝ) :
    ‖heisenbergTime Q A t-heisenbergTime R A t‖≤2*‖A‖*‖Q-R‖*|t| := by
  have h := norm_realTimeCut_sub_le_abs_mul Q R A hQ t (2*‖A‖*‖Q-R‖)
    (fun s _=> by
      have hz : ‖R-Q‖=‖Q-R‖ := norm_sub_rev R Q
      calc
        _ ≤ ‖(R-Q)*heisenbergTime R A s‖+‖heisenbergTime R A s*(R-Q)‖ := norm_sub_le ..
        _ ≤ _ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
        _ = _ := by rw [norm_heisenbergTime_spectral _ _ hR,hz]; ring)
  exact h.trans_eq (by ring)

omit [Nonempty n] in
theorem exterior_orbit_exponential_close {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hR : R.IsHermitian) (A : Matrix n n ℂ) (x : ℝ)
    (hQR : ‖Q-R‖≤Real.exp (-x)) (t : ℝ) :
    ‖heisenbergTime Q A t-heisenbergTime R A t‖≤2*‖A‖*min 1 (Real.exp (-x+|t|)) := by
  rw [mul_min_of_nonneg _ _ (by positivity : 0≤2*‖A‖)]
  apply le_min
  · rw [mul_one,two_mul]
    simpa only [norm_heisenbergTime_spectral _ _ hQ,norm_heisenbergTime_spectral _ _ hR] using
      norm_sub_le (heisenbergTime Q A t) (heisenbergTime R A t)
  · apply (exterior_orbit_perturbation_linear hQ hR A t).trans
    rw [mul_assoc,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul hQR (by linarith only [Real.add_one_le_exp |t|]) (abs_nonneg _) (Real.exp_pos _).le

omit [Nonempty n] in
theorem exterior_heisenberg_diff_data {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hR : R.IsHermitian) (A B : Matrix n n ℂ) (x : ℝ)
    (hQR : ‖Q-R‖≤Real.exp (-x)) (hAB : ‖A-B‖≤Real.exp (-x)) (t : ℝ) :
    ‖heisenbergTime Q A t-heisenbergTime R B t‖≤
      (2*‖A‖+1)*Real.exp (-x+|t|) := by
  have h₁ := exterior_orbit_exponential_close hQ hR A x hQR t
  have h₂ : ‖heisenbergTime R A t-heisenbergTime R B t‖≤Real.exp (-x+|t|) := by
    have he : heisenbergTime R A t-heisenbergTime R B t=heisenbergTime R (A-B) t := by
      simp only [heisenbergTime,Matrix.mul_sub,Matrix.sub_mul]
    rw [he,norm_heisenbergTime_spectral _ _ hR]
    exact hAB.trans (Real.exp_le_exp.mpr (by linarith only [abs_nonneg t]))
  calc
    _ ≤ ‖heisenbergTime Q A t-heisenbergTime R A t‖+
        ‖heisenbergTime R A t-heisenbergTime R B t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2*‖A‖)*Real.exp (-x+|t|)+Real.exp (-x+|t|) := add_le_add
      (h₁.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))) h₂
    _ = _ := by ring

theorem exterior_heat_continuous_on {I : Type*} [PseudoMetricSpace I] {s : Set I}
    (Q : I→Matrix n n ℂ) (hQ : ∀s,Q s |>.IsHermitian) (hQcon : ContinuousOn Q s)
    {j : Type v} [Fintype j] (p : j→Matrix n n ℂ)
    (hp : ∀i,(p i).IsHermitian) (hn : ∀i,‖p i‖≤1) (t : ℝ) (ht : 0≤t) :
    ContinuousOn (fun x=>exteriorDoubledHeatEuclidean (hQ x) p t) s := by
  obtain ⟨C,c,hC,hc,hEnvelope⟩ :=
    exterior_doubled_cut_from_real_time.{u,v} (D:=2) (ν:=1) (by norm_num) (by norm_num)
  intro x hx
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hLim : Filter.Tendsto (fun (r : ℕ) => t*(Fintype.card j:ℝ)*C*Real.exp (-c*(r:ℝ)))
      Filter.atTop (nhds 0) := by
    have he := (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hc) tendsto_natCast_atTop_atTop))
    simpa using he.const_mul (t*(Fintype.card j:ℝ)*C)
  obtain ⟨r,hr⟩ := ((tendsto_order.mp hLim).2 ε hε).exists
  have hδ : 0<Real.exp (-((r:ℝ)-1)) := Real.exp_pos _
  obtain ⟨δ,hδ',hNear⟩ := Metric.continuousWithinAt_iff.mp (hQcon x hx) _ hδ
  refine ⟨δ,hδ',fun y hy hyx=>?_⟩
  have h := hNear hy hyx
  rw [dist_eq_norm,norm_sub_rev] at h
  have hcl (i : j) (z : ℝ) :
      ‖heisenbergTime (Q x) (p i) z-heisenbergTime (Q y) (p i) z‖≤
        2*min 1 (Real.exp (-((r:ℝ)-1)+1*|z|)) := by
    rw [one_mul]
    apply (exterior_orbit_exponential_close (hQ x) (hQ y) (p i) ((r:ℝ)-1) h.le z).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [hn i])
      (le_min zero_le_one (Real.exp_pos _).le)
  rw [dist_eq_norm,norm_sub_rev]
  exact ((hEnvelope (hQ x) (hQ y) p hp hn r hcl).2 t ht).trans_lt hr

omit [Nonempty n] in
theorem exterior_screen_diff_of_close_data {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hR : R.IsHermitian) (A B : Matrix n n ℂ) (x : ℝ)
    (hQR : ‖Q-R‖≤Real.exp (-x)) (hAB : ‖A-B‖≤Real.exp (-x)) :
    ‖gibbsSourceScreen Q A-gibbsSourceScreen R B‖≤
      (2*sechExpMoment 1)^2*(2*‖A‖+1)*Real.exp (-x) := by
  have hπ : (1:ℝ)<2*Real.pi := by linarith only [Real.pi_gt_three]
  have hbd (s : ℝ) (hs : s∈Ι (0:ℝ) 1) :
      ‖modularSechScreen Q (modularSechScreen Q A s) s-
        modularSechScreen R (modularSechScreen R B s) s‖≤
        (2*sechExpMoment 1)^2*(2*‖A‖+1)*Real.exp (-x) := by
    rw [uIoc_of_le (by norm_num)] at hs
    apply (modularDoubleSech_of_history hQ hR A B (s:=s) (κ:=1)
      (b:=(2*‖A‖+1)*Real.exp (-x)) (by rw [abs_of_nonneg hs.1.le]; exact hs.2)
      (by norm_num) hπ (by positivity) (fun t=>?_)).trans_eq (by ring)
    have h := exterior_heisenberg_diff_data hQ hR A B x hQR hAB t
    rwa [one_mul,mul_assoc,←Real.exp_add]
  unfold gibbsSourceScreen
  rw [←intervalIntegral.integral_sub ((modularDoubleSech_continuous hQ A).intervalIntegrable _ _)
    ((modularDoubleSech_continuous hR B).intervalIntegrable _ _)]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

omit [Nonempty n] in
theorem exterior_screen_continuous_on {I : Type*} [PseudoMetricSpace I] {s : Set I}
    (Q X : I→Matrix n n ℂ) (hQ : ∀t,(Q t).IsHermitian)
    (hQcon : ContinuousOn Q s) (hX : ContinuousOn X s) :
    ContinuousOn (fun t=>gibbsSourceScreen (Q t) (X t)) s := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let b := (2*sechExpMoment 1)^2*(2*‖X t‖+1)
  have hLim : Filter.Tendsto (fun (x : ℝ) => b*Real.exp (-x)) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).const_mul b
  obtain ⟨x,hx⟩ := ((tendsto_order.mp hLim).2 ε hε).exists
  have hδ := Real.exp_pos (-x)
  obtain ⟨δ,hδ',hNear⟩ := Metric.continuousWithinAt_iff.mp (hQcon t ht) _ hδ
  obtain ⟨γ,hγ',hObs⟩ := Metric.continuousWithinAt_iff.mp (hX t ht) _ hδ
  refine ⟨min δ γ,lt_min hδ' hγ',fun u hu hdist=>?_⟩
  have hq := hNear hu (hdist.trans_le (min_le_left ..))
  have ho := hObs hu (hdist.trans_le (min_le_right ..))
  rw [dist_eq_norm,norm_sub_rev] at hq ho ⊢
  exact (exterior_screen_diff_of_close_data (hQ t) (hQ u) (X t) (X u) x hq.le ho.le).trans_lt hx

theorem exterior_gibbs_state_continuous_on {I : Type*} [TopologicalSpace I] {s : Set I}
    (Q : I→Matrix n n ℂ) (hQ : ∀t,(Q t).IsHermitian) (h : ContinuousOn Q s) :
    ContinuousOn (fun t=>gibbsState (Q t) (hQ t)) s := by
  have hw : ContinuousOn (fun t=>gibbsWeight (Q t)) s := by
    unfold gibbsWeight
    let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
    exact NormedSpace.exp_continuous.comp_continuousOn h.neg
  have hz : ContinuousOn (fun t=>partitionFunction (Q t)) s := by
    unfold partitionFunction
    apply Complex.continuous_re.comp_continuousOn
    exact (Matrix.traceLinearMap (n:=n) (R:=ℂ) (α:=ℂ)).toContinuousLinearMap.continuous.comp_continuousOn hw
  unfold gibbsState
  exact (hz.inv₀ fun t _=>(partitionFunction_pos (Q t) (hQ t)).ne').smul hw

theorem exterior_multiplier_continuous (left : Bool) :
    Continuous (exteriorMultiplier (n:=n) left) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro A B
  rw [dist_eq_norm,dist_eq_norm,←exterior_multiplier_sub]
  simpa using exterior_multiplier_norm_le left (A-B)

theorem exterior_source_continuous_on {I : Type*} [PseudoMetricSpace I] {s : Set I}
    (Q X : I→Matrix n n ℂ) (hQ : ∀t,(Q t).IsHermitian)
    (hQcon : ContinuousOn Q s) (hX : ContinuousOn X s) :
    ContinuousOn (fun t=>exteriorNormalizedGibbsSource (hQ t) (X t)) s := by
  let c t := (gibbsState (Q t) (hQ t)*X t).trace.re
  have hc : ContinuousOn c s := Complex.continuous_re.comp_continuousOn
    ((Matrix.traceLinearMap (n:=n) (R:=ℂ) (α:=ℂ)).toContinuousLinearMap.continuous.comp_continuousOn
      ((exterior_gibbs_state_continuous_on Q hQ hQcon).mul hX))
  let D (t : I) := gibbsSourceScreen (Q t) (X t)-(c t:ℂ) • (1:Matrix n n ℂ)
  have hD : ContinuousOn D s := (exterior_screen_continuous_on Q X hQ hQcon hX).sub
    ((Complex.continuous_ofReal.comp_continuousOn hc).smul continuousOn_const)
  change ContinuousOn (fun t=>(-1/4:ℂ) • (exteriorMultiplier true (D t)+exteriorMultiplier false (D t))) s
  exact ContinuousOn.const_smul (((exterior_multiplier_continuous true).comp_continuousOn hD).add
    ((exterior_multiplier_continuous false).comp_continuousOn hD)) (-1/4:ℂ)

end TFIMCKG
