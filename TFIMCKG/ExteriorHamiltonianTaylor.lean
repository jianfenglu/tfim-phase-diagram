module
public import TFIMCKG.RealTimeCut
public import TFIMCKG.GaussianCutHS

/-! Operator-norm Taylor remainder for the true Hamiltonian Heisenberg
evolution. Its bound is in terms of the local double commutator only. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator Interval
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem heisenberg_commutator_self (Q A : Matrix n n ℂ) (s : ℝ) :
    Q*heisenbergTime Q A s-heisenbergTime Q A s*Q=heisenbergTime Q (Q*A-A*Q) s := by
  unfold heisenbergTime
  have hL : Commute Q (NormedSpace.exp ((Complex.I*(s:ℂ)) • Q)) :=
    ((Commute.refl Q).smul_right _).exp_right
  have hR : Commute Q (NormedSpace.exp ((-Complex.I*(s:ℂ)) • Q)) :=
    ((Commute.refl Q).smul_right _).exp_right
  let X := NormedSpace.exp ((Complex.I*(s:ℂ)) • Q)
  let Y := NormedSpace.exp ((-Complex.I*(s:ℂ)) • Q)
  change Q*(X*A*Y)-(X*A*Y)*Q=X*(Q*A-A*Q)*Y
  calc
    _=(Q*X)*A*Y-X*A*(Y*Q) := by noncomm_ring
    _=_ := by rw [show Q*X=X*Q from hL.eq,show Y*Q=Q*Y from hR.eq.symm];noncomm_ring

theorem exterior_heisenberg_difference_norm {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) {t : ℝ} (ht : 0≤t) :
    ‖heisenbergTime Q A t-A‖≤t*‖Q*A-A*Q‖ := by
  have d (s : ℝ) := hasDerivAt_heisenbergTime_cut Q A s
  have hh : ‖heisenbergTime Q A t-heisenbergTime Q A 0‖≤∫ s in (0:ℝ)..t, ‖Q*A-A*Q‖ := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le ht
    · exact (continuous_iff_continuousAt.mpr fun s => (d s).continuousAt).continuousOn
    · exact fun s _ => (d s).differentiableAt.differentiableWithinAt
    · filter_upwards [] with s hs
      rw [(d s).deriv, norm_smul,Complex.norm_I, one_mul,heisenberg_commutator_self,norm_heisenbergTime_spectral _ _ hQ]
    · exact intervalIntegrable_const
  simpa using hh

theorem exterior_heisenberg_taylor_norm {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) {t : ℝ} (ht : 0≤t) :
    ‖(heisenbergTime Q A t-A)-(t*Complex.I) • (Q*A-A*Q)‖≤
      t^2*‖Q*(Q*A-A*Q)-(Q*A-A*Q)*Q‖ := by
  let B := Q*A-A*Q
  let C := ‖Q*B-B*Q‖
  let F (s : ℝ) := heisenbergTime Q A s-s • (Complex.I • B)
  have d (s : ℝ) := (hasDerivAt_heisenbergTime_cut Q A s).sub ((hasDerivAt_id s).smul_const (Complex.I • B))
  have he : heisenbergTime Q A - (fun y : ℝ => id y • (Complex.I • B)) = F := rfl
  simp only [he,one_smul,heisenberg_commutator_self,←smul_sub] at d
  have hh : ‖F t-F 0‖≤∫ s in (0:ℝ)..t, t*C := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le ht
    · exact (continuous_iff_continuousAt.mpr fun s => (d s).continuousAt).continuousOn
    · exact fun s _ => (d s).differentiableAt.differentiableWithinAt
    · filter_upwards [] with s hs
      rw [(d s).deriv,norm_smul,Complex.norm_I,one_mul]
      exact (exterior_heisenberg_difference_norm hQ B hs.1.le).trans (mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg _))
    · exact intervalIntegrable_const
  have hF : F t-F 0=(heisenbergTime Q A t-A)-(t*Complex.I) • (Q*A-A*Q) := by
    dsimp only [F,B]
    rw [heisenbergTime_zero,zero_smul,sub_zero,←smul_assoc t Complex.I,Complex.real_smul]
    abel
  rw [hF] at hh
  simpa [C,B,pow_two,mul_assoc] using hh

end TFIMCKG
