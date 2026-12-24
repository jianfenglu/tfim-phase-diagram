module
public import TFIMCKG.ExteriorTiltedNormalizedSourceBudget
public import TFIMCKG.TransportGibbsScreenCut

/-! The regular Gibbs-amplitude source is globally Lipschitz in the
spectral perturbation, even around an arbitrary large exterior tilt.
This pays the reinstatement difference independently of joint LPPL. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Interval
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private theorem exterior_tilt_realTime_lipschitz_pos
    {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian) (A : Matrix n n ℂ)
    (t : ℝ) (ht : 0≤t) :
    ‖heisenbergTime R A t-heisenbergTime Q A t‖≤2*‖R-Q‖*‖A‖*t := by
  let c := 2*‖R-Q‖*‖A‖
  have hi : IntervalIntegrable (fun _ : ℝ=>c) volume 0 t :=
    continuous_const.intervalIntegrable _ _
  have hh := norm_realTimeCut_sub_le_integral R Q A hR ht _ hi (fun s _=>by
    calc
      _ ≤ ‖(Q-R)*heisenbergTime Q A s‖+‖heisenbergTime Q A s*(Q-R)‖ := norm_sub_le ..
      _ ≤ ‖Q-R‖*‖heisenbergTime Q A s‖+‖heisenbergTime Q A s‖*‖Q-R‖ :=
        add_le_add (norm_mul_le ..) (norm_mul_le ..)
      _ = c := by rw [norm_heisenbergTime_spectral _ _ hQ,norm_sub_rev]; unfold c; ring)
  apply hh.trans_eq
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  unfold c
  ring

private theorem exterior_tilt_realTime_neg_ham (Q A : Matrix n n ℂ) (t : ℝ) :
    heisenbergTime (-Q) A (-t)=heisenbergTime Q A t := by
  simp only [heisenbergTime,Complex.ofReal_neg,mul_neg,smul_neg,neg_smul,neg_neg]

theorem exterior_tilt_realTime_lipschitz
    {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian) (A : Matrix n n ℂ)
    (t : ℝ) :
    ‖heisenbergTime R A t-heisenbergTime Q A t‖≤2*‖R-Q‖*‖A‖*|t| := by
  by_cases ht : 0≤t
  · rw [abs_of_nonneg ht]
    exact exterior_tilt_realTime_lipschitz_pos hQ hR A t ht
  · have h := exterior_tilt_realTime_lipschitz_pos hQ.neg hR.neg A (-t) (by linarith)
    rw [exterior_tilt_realTime_neg_ham,exterior_tilt_realTime_neg_ham,neg_sub_neg,norm_sub_rev Q R] at h
    rw [abs_of_neg (lt_of_not_ge ht)]
    exact h

theorem exterior_tilt_screen_lipschitz
    {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian) (A : Matrix n n ℂ) :
    ‖gibbsSourceScreen R A-gibbsSourceScreen Q A‖ ≤
      (2*sechExpMoment 1)^2*(2*‖R-Q‖*‖A‖) := by
  let F := fun s : ℝ=>modularSechScreen R (modularSechScreen R A s) s
  let G := fun s : ℝ=>modularSechScreen Q (modularSechScreen Q A s) s
  change ‖(∫ s : ℝ in (0:ℝ)..1,F s)-(∫ s : ℝ in (0:ℝ)..1,G s)‖≤_
  rw [←intervalIntegral.integral_sub ((modularDoubleSech_continuous hR A).intervalIntegrable 0 1)
    ((modularDoubleSech_continuous hQ A).intervalIntegrable 0 1)]
  suffices h : ∀ s∈Ι (0:ℝ) 1, ‖F s-G s‖≤(2*sechExpMoment 1)^2*(2*‖R-Q‖*‖A‖) by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const h
  intro s hs
  rw [uIoc_of_le (by norm_num)] at hs
  have hss : |s|≤1 := by rw [abs_of_nonneg hs.1.le]; exact hs.2
  have hk : (1:ℝ)<2*Real.pi := by linarith [Real.pi_gt_three]
  apply modularDoubleSech_of_history hR hQ A A hss zero_le_one hk (by positivity)
  intro v
  apply (exterior_tilt_realTime_lipschitz hQ hR A v).trans
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp |v|]) (by positivity)

/-- The exact normalized source Lipschitz estimate needed after restoring
the frozen terms that touch the source collar. -/
theorem exterior_tilt_normalized_source_lipschitz
    {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian) (A : Matrix n n ℂ) :
    ‖exteriorNormalizedGibbsSource hR A-exteriorNormalizedGibbsSource hQ A‖ ≤
      ((2*sechExpMoment 1)^2+1/2)*‖R-Q‖*‖A‖ := by
  apply (exterior_tilt_source_difference_bound hQ hR A).trans
  apply (add_le_add (div_le_div_of_nonneg_right (exterior_tilt_screen_lipschitz hQ hR A) (by norm_num))
    (div_le_div_of_nonneg_right (exterior_tilt_gibbs_test_lipschitz hQ hR A) (by norm_num))).trans_eq
  ring

end TFIMCKG
