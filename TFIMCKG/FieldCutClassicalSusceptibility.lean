module
public import TFIMCKG.FieldCutThermalCriticalRates
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! At zero transverse field the imaginary-time correlator is exactly
the equal-time Born correlation. The susceptibility argument therefore
also covers the classical intercept, without an Ising exponent input. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace MeasureTheory
open scoped Topology BigOperators Classical Interval Matrix Matrix.Norms.Operator

theorem criticalTimeMean_field_continuous (L : ℕ) (b : Boundary) (K : ℝ) (x y : Site L) :
    Continuous (fun g : ℝ=>criticalTimeMean L b K g x y) := by
  let f (g u : ℝ) := tfimCriticalTraceCorrelation L b K g x y u
  have hF : Continuous (Function.uncurry f) := by
    let Q (z : ℝ×ℝ) := hamiltonian L b K z.1
    have hQ : Continuous Q := by unfold Q hamiltonian; fun_prop
    have hde : Continuous (fun z => partitionFunction (Q z)) :=
      Complex.continuous_re.comp (NormedSpace.exp_continuous.comp hQ.neg).matrix_trace
    have hNu : Continuous (fun z : ℝ×ℝ => (exp ((1-z.2) • (-Q z)) * pauliZ x *
        exp (z.2 • (-Q z)) * pauliZ y).trace.re) := by
      apply Complex.continuous_re.comp
      apply Continuous.matrix_trace
      exact (((NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_snd).smul hQ.neg)).mul
        continuous_const).mul (NormedSpace.exp_continuous.comp (continuous_snd.smul hQ.neg))).mul continuous_const
    exact hNu.div hde (fun z=>(partitionFunction_pos _ (hamiltonian_isHermitian L b K z.1)).ne')
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1

theorem criticalTimeMean_classical_eq_born (L : ℕ) (b : Boundary) (K : ℝ) (x y : Site L) :
    criticalTimeMean L b K 0 x y = criticalBornCorrelation L b K 0 x y := by
  let Q := hamiltonian L b K 0
  have hEq : tfimCriticalTraceCorrelation L b K 0 x y = fun _ =>
      criticalBornCorrelation L b K 0 x y := by
    funext t
    have hQ : Q = Matrix.diagonal (fun s : SpinConfig (Site L) => ((-K*bondSum b s : ℝ):ℂ)) := by
      simpa [classicalSpinEnergy,neg_mul] using (zeroField_hamiltonian_eq_diagonal L b K)
    let E (s : SpinConfig (Site L)) := K*bondSum b s
    have hQ' : -Q = Matrix.diagonal (fun s=>((E s:ℝ):ℂ)) := by
      rw [hQ,Matrix.diagonal_neg]
      congr 1
      funext s
      simp [E]
    have hZ (x : Site L) : pauliZ x = Matrix.diagonal (fun s : SpinConfig (Site L) => ((spin (s x):ℝ):ℂ)) := by
      ext i j
      by_cases h : i=j <;> simp [pauliZ,h]
    have hExp (u : ℝ) : exp (u • (-Q)) = Matrix.diagonal (fun s=>((Real.exp (u*E s)):ℂ)) := by
      rw [hQ',←Matrix.diagonal_smul,Matrix.exp_diagonal]
      congr 1
      funext s
      simp only [Pi.exp_def,Pi.smul_apply,Complex.real_smul,←Complex.ofReal_mul]
      rw [←Complex.exp_eq_exp_ℂ]
      exact (Complex.ofReal_exp _).symm
    have hWt : gibbsWeight Q = Matrix.diagonal (fun s=>((Real.exp (E s)):ℂ)) := by
      rw [gibbsWeight,←one_smul ℝ (-Q),hExp]
      simp only [one_mul]
    change (exp ((1-t) • (-Q)) * pauliZ x * exp (t • (-Q)) * pauliZ y).trace.re /
      partitionFunction Q = _
    rw [hExp,hExp,hZ x,hZ y]
    unfold criticalBornCorrelation orderedGibbsMass gibbsState
    change _ = ∑ z, spin (z x) * spin (z y) * (((partitionFunction Q)⁻¹ • gibbsWeight Q) z z).re
    rw [hWt]
    simp only [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,←Complex.ofReal_mul,
      ← Complex.ofReal_sum,Complex.ofReal_re,Matrix.smul_apply,Matrix.diagonal_apply_eq,
      Complex.real_smul,Complex.ofReal_re,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    have h := Real.exp_add ((1-t)*E s) (t*E s)
    have harg : (1-t)*E s+t*E s=E s := by ring
    rw [harg] at h
    rw [h]
    ring
  rw [criticalTimeMean,hEq,intervalIntegral.integral_const]
  simp

private def fieldSusceptibilityFieldSeq (n : ℕ) : ℝ := 1/((n:ℝ)+1)

private theorem fieldSusceptibilityFieldSeq_pos (n : ℕ) : 0 < fieldSusceptibilityFieldSeq n := by
  unfold fieldSusceptibilityFieldSeq
  positivity

private theorem fieldSusceptibilityFieldSeq_tendsto : Tendsto fieldSusceptibilityFieldSeq atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem fieldClassicalTimeMean_centered_mono {r R : ℕ} (h : r<R)
    (K : ℝ) (hK : 0≤K) (x y : Site (2*r+1)) :
    criticalTimeMean (2*r+1) .free K 0 x y ≤ criticalTimeMean (2*R+1) .free K 0
      (criticalCenteredEmbedding h x) (criticalCenteredEmbedding h y) := by
  exact le_of_tendsto_of_tendsto'
    (((criticalTimeMean_field_continuous _ .free K x y).continuousAt (x:=0)).tendsto.comp
      fieldSusceptibilityFieldSeq_tendsto)
    (((criticalTimeMean_field_continuous _ .free K (criticalCenteredEmbedding h x)
      (criticalCenteredEmbedding h y)).continuousAt (x:=0)).tendsto.comp fieldSusceptibilityFieldSeq_tendsto)
    (fun n=>criticalTimeMean_centered_mono h K _ hK (fieldSusceptibilityFieldSeq_pos n) x y)

theorem criticalTimeSusceptibility_field_continuous (L : ℕ) (b : Boundary) (K : ℝ) (x : Site L) :
    Continuous (fun g : ℝ=>criticalTimeSusceptibility L b K g x) := by
  unfold criticalTimeSusceptibility
  exact continuous_finsetSum _ (fun y _=> criticalTimeMean_field_continuous L b K x y)

private theorem fieldClassicalTimeSusceptibility_free_le_periodic {r L : ℕ} [NeZero L]
    (h : 2*r+3≤L) (K : ℝ) (hK : 0≤K) :
    criticalTimeSusceptibility (2*r+1) .free K 0 (criticalBoxCenter r) ≤
      criticalTimeSusceptibility L .periodic K 0 (0,0) := by
  exact le_of_tendsto_of_tendsto'
    (((criticalTimeSusceptibility_field_continuous _ .free K _).continuousAt (x:=0)).tendsto.comp
      fieldSusceptibilityFieldSeq_tendsto)
    (((criticalTimeSusceptibility_field_continuous _ .periodic K _).continuousAt (x:=0)).tendsto.comp
      fieldSusceptibilityFieldSeq_tendsto)
    (fun n=>criticalTimeSusceptibility_free_le_periodic h K _ hK (fieldSusceptibilityFieldSeq_pos n))

theorem tfim_criticalTimeSusceptibility_linear_at_classical_intercept (R : ℕ) :
    let K := tfimThermalCriticalCoupling 0
    (R:ℝ)/(4*K) ≤ criticalTimeSusceptibility (2*R+1) .free K 0 (criticalBoxCenter R) := by
  intro K
  have hK : 0 < K := tfim_thermalCriticalCoupling_pos (le_rfl : (0:ℝ)≤0)
  let f (y : Site (2*R+1)) := criticalTimeMean (2*R+1) .free K 0 (criticalBoxCenter R) y
  let S (r : ℕ) := Finset.univ.filter (fun y : Site (2*R+1) => criticalRadiusIndex R y = r)
  have hf (y) : 0 ≤ f y := by
    unfold f
    rw [criticalTimeMean_classical_eq_born]
    exact criticalBornCorrelation_classical_nonneg _ _ _ hK.le _ _
  have hr (r : ℕ) (hrR : r < R) : 1/(4*K) ≤ ∑ y ∈ S r, f y := by
    have hc : criticalCenteredEmbedding hrR (criticalBoxCenter r) = criticalBoxCenter R := by
      apply Prod.ext <;> apply Fin.ext <;> change R-r+r=R <;> omega
    have ho := critical_exit_at_thermalThreshold_simon (le_rfl : (0:ℝ)≤0)
      (tfim_thermalOrderedSet_nonempty 0 le_rfl) r
    dsimp only at ho
    simp only [mul_zero,Real.exp_zero,mul_one] at ho
    simp_rw [← criticalTimeMean_classical_eq_born] at ho
    change 1 ≤ K * ∑ e : CriticalSquareExit r,
      criticalTimeMean (2*r+1) .free K 0 (criticalBoxCenter r) (criticalExitInner r e) at ho
    apply (div_le_iff₀ (by positivity : 0 < 4*K)).mpr
    calc
      1 ≤ K * ∑ e : CriticalSquareExit r,
          criticalTimeMean (2*r+1) .free K 0 (criticalBoxCenter r) (criticalExitInner r e) := ho
      _ ≤ K * ∑ e : CriticalSquareExit r, f (criticalCenteredEmbedding hrR (criticalExitInner r e)) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        apply Finset.sum_le_sum
        intro e _
        simpa only [f,← hc] using fieldClassicalTimeMean_centered_mono hrR K hK.le
          (criticalBoxCenter r) (criticalExitInner r e)
      _ ≤ K * (4 * ∑ y ∈ S r, f y) := mul_le_mul_of_nonneg_left (criticalExitFace_sum_le hrR f hf) hK.le
      _ = _ := by ring
  change _ ≤ ∑ y, f y
  calc
    _ = ∑ _r ∈ Finset.range R, 1/(4*K) := by simp [nsmul_eq_mul]; ring
    _ ≤ ∑ r ∈ Finset.range R, ∑ y ∈ S r, f y := Finset.sum_le_sum
      (fun r hrR => hr r (Finset.mem_range.mp hrR))
    _ ≤ ∑ y, f y := by
      unfold S
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro y _
      by_cases he : criticalRadiusIndex R y ∈ Finset.range R
      · rw [Finset.sum_eq_single_of_mem (criticalRadiusIndex R y) he]
        · simp
        · intro r _ hne; simp [hne.symm]
      · refine (Finset.sum_eq_zero (fun r hr => ?_)).le.trans (hf y)
        have hn : criticalRadiusIndex R y ≠ r := fun h => he (h.symm ▸ hr)
        simp [hn]

theorem tfim_criticalPeriodicSusceptibility_diverges_at_classical_intercept :
    Tendsto (fun L : ℕ => criticalTimeSusceptibility (L+1) .periodic
      (tfimThermalCriticalCoupling 0) 0 (0,0)) atTop atTop := by
  let K := tfimThermalCriticalCoupling 0
  have hK : 0<K := tfim_thermalCriticalCoupling_pos le_rfl
  apply tendsto_atTop.2
  intro B
  obtain ⟨R,hR⟩ := exists_nat_ge (B*(4*K))
  have hB := ((le_div_iff₀ (by positivity : 0 < 4*K)).mpr hR).trans
    (tfim_criticalTimeSusceptibility_linear_at_classical_intercept R)
  filter_upwards [eventually_ge_atTop (2*R+2)] with L hL
  exact hB.trans (fieldClassicalTimeSusceptibility_free_le_periodic (L:=L+1) (by omega) K hK.le)

theorem tfim_criticalTimeSusceptibility_linear_all_fields {g : ℝ} (hg : 0≤g) (R : ℕ) :
    let K := tfimThermalCriticalCoupling g
    (R:ℝ)/(4*K) ≤ criticalTimeSusceptibility (2*R+1) .free K g (criticalBoxCenter R) := by
  rcases hg.eq_or_lt with h|h
  · subst g
    exact tfim_criticalTimeSusceptibility_linear_at_classical_intercept R
  · exact tfim_criticalTimeSusceptibility_linear_at_fixed_field h R

theorem tfim_criticalPeriodicSusceptibility_diverges_all_fields {g : ℝ} (hg : 0≤g) :
    Tendsto (fun L : ℕ => criticalTimeSusceptibility (L+1) .periodic
      (tfimThermalCriticalCoupling g) g (0,0)) atTop atTop := by
  rcases hg.eq_or_lt with h|h
  · subst g
    exact tfim_criticalPeriodicSusceptibility_diverges_at_classical_intercept
  · exact tfim_criticalPeriodicSusceptibility_diverges_at_fixed_field h

end TFIMCKG
