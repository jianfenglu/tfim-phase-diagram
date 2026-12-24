module
public import TFIMCKG.ExteriorWordClockClosure
public import TFIMCKG.ExteriorPhysicalProposalTail
public import TFIMCKG.RealTimeCut
public import Mathlib.Analysis.Calculus.MeanValue

/-! The small real-time window costs only the local commutator, not the
extensive Hamiltonian norm or the spectral condition number of the state. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exterior_heisenbergTime_sub_bound (Q X : Matrix n n ℂ) (hQ : Q.IsHermitian) (v : ℝ) :
    ‖heisenbergTime Q X v-X‖≤‖Q*X-X*Q‖*|v| := by
  have hd (s : ℝ) := hasDerivAt_heisenbergTime_cut Q X s
  have he (s : ℝ) : Q*heisenbergTime Q X s-heisenbergTime Q X s*Q =
      heisenbergTime Q (Q*X-X*Q) s := by
    unfold heisenbergTime
    let U := NormedSpace.exp ((Complex.I*(s:ℂ)) • Q)
    let V := NormedSpace.exp ((-Complex.I*(s:ℂ)) • Q)
    change Q*(U*X*V)-(U*X*V)*Q=U*(Q*X-X*Q)*V
    have hU : Commute Q U := (Commute.refl Q).smul_right _ |>.exp_right
    have hV : Commute V Q := (Commute.refl Q).smul_left _ |>.exp_left
    calc
      _ = (Q*U)*X*V-U*X*(V*Q) := by noncomm_ring
      _ = _ := by rw [hU.eq,hV.eq];noncomm_ring
  have hnorm (s : ℝ) : ‖deriv (heisenbergTime Q X) s‖ ≤ ‖Q*X-X*Q‖ := by
    rw [(hd s).deriv,norm_smul,Complex.norm_I,one_mul,he s,norm_heisenbergTime_spectral _ _ hQ]
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s).differentiableAt) (fun s _ => hnorm s) (mem_univ (0:ℝ)) (mem_univ v)
  simpa only [heisenbergTime_zero,sub_zero,Real.norm_eq_abs] using h

theorem exterior_tfim_supported_time_sub_bound (L : ℕ) (b : Boundary) (K g v : ℝ)
    (B : Finset (Site L)) (X : SpinCutMatrix (Site L)) (hX : X∈spinCutAlgebra (B:Set _)) :
    ‖heisenbergTime (hamiltonian L b K g) X v-X‖≤10*max |K| |g| *(B.card:ℝ)*‖X‖*|v| := by
  have h := exterior_tfim_ad_growth L b K g 1 B X hX
  simp only [pow_one,Nat.ascFactorial_succ,Nat.ascFactorial_zero,Nat.zero_add,Nat.mul_one,exteriorAd_apply] at h
  exact (exterior_heisenbergTime_sub_bound _ _ (hamiltonian_isHermitian L b K g) v).trans
    (mul_le_mul_of_nonneg_right h (abs_nonneg _))

theorem exterior_heisenbergTime_sub_add (Q X A : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (v : ℝ) :
    ‖heisenbergTime Q A v-X‖≤‖A-X‖+‖Q*X-X*Q‖*|v| := by
  have he : heisenbergTime Q A v-X =
      heisenbergTime Q (A-X) v + (heisenbergTime Q X v-X) := by
    unfold heisenbergTime
    noncomm_ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_heisenbergTime_spectral Q (A-X) hQ v).le) (exterior_heisenbergTime_sub_bound Q X hQ v))

end TFIMCKG
