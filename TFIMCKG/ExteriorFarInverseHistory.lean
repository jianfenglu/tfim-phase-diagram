module
public import TFIMCKG.ExteriorLROverlap
public import TFIMCKG.ExteriorLRSupportedFlow
public import TFIMCKG.GaussianCutFilter
import all TFIMCKG.GaussianCutFilter

/-! The inverse real-time step of Appendix A Lemma 5.2. To commute an
observable with a distant filtered operator, evolve the *central* cut
backwards. Evolving the remote test forwards and cutting near it gives
the wrong distance when an arbitrary exterior tilt is nearby. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exterior_far_inv_real_time {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (A : Matrix n n ℂ) (t : ℝ) :
    heisenbergTime Q (heisenbergTime Q A t) (-t)=A := by
  rw [heisenbergTime_add_cut hQ,neg_add_cancel]
  simp [heisenbergTime]

theorem exterior_far_comm_norm_invert {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (O A : Matrix n n ℂ) (t : ℝ) :
    ‖O*heisenbergTime Q A t-heisenbergTime Q A t*O‖ =
      ‖heisenbergTime Q O (-t)*A-A*heisenbergTime Q O (-t)‖ := by
  rw [←norm_heisenbergTime_spectral Q _ hQ (-t)]
  have hs (P R : Matrix n n ℂ) :
      heisenbergTime Q (P-R) (-t)=heisenbergTime Q P (-t)-heisenbergTime Q R (-t) := by
    simp only [heisenbergTime,mul_sub,sub_mul]
  rw [hs,heisenbergTime_mul,heisenbergTime_mul,exterior_far_inv_real_time hQ]

theorem exterior_far_comm_from_inverse_cut {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (O O₀ A P : Matrix n n ℂ) (t d e : ℝ) (hP : Commute P A)
    (h1 : ‖O-O₀‖≤d) (h2 : ‖heisenbergTime Q O₀ (-t)-P‖≤e) :
    ‖O*heisenbergTime Q A t-heisenbergTime Q A t*O‖≤2*‖A‖*(d+e) := by
  rw [exterior_far_comm_norm_invert hQ]
  let D := heisenbergTime Q O (-t)
  have hDP : ‖D-P‖≤d+e := by
    apply (norm_sub_le_norm_sub_add_norm_sub D (heisenbergTime Q O₀ (-t)) P).trans
    apply add_le_add _ h2
    have he : D-heisenbergTime Q O₀ (-t)=heisenbergTime Q (O-O₀) (-t) := by
      unfold D; simp only [heisenbergTime,mul_sub,sub_mul]
    rw [he,norm_heisenbergTime_spectral _ _ hQ]
    exact h1
  have he : D*A-A*D=(D-P)*A-A*(D-P) := by
    rw [sub_mul,mul_sub,hP.eq]; abel
  change ‖D*A-A*D‖≤_
  rw [he]
  have h := (norm_sub_le ((D-P)*A) (A*(D-P))).trans
    (add_le_add (norm_mul_le (D-P) A) (norm_mul_le A (D-P)))
  have h' := mul_le_mul_of_nonneg_left hDP (show 0≤2*‖A‖ by positivity)
  linarith only [h,h',mul_comm ‖A‖ ‖D-P‖]

/-- The transferred estimate on actual doubled operators. The cut
hypothesis describes the inverse history under the actual (possibly
unbounded-tilted) doubled Hamiltonian in matrix coordinates. No scalar
bound on the ambient Hamiltonian is used or inferred here. -/
theorem exterior_far_doubled_comm_from_inverse_cut {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q O O₀ A P : ExteriorLRDoubledMatrix ι) (hQ : Q.IsHermitian)
    (X Y : Set ι) (hXY : Disjoint X Y)
    (hP : exteriorDoubledLocalCLM X (exteriorLRMatrixMap ι P))
    (hA : exteriorDoubledLocalCLM Y (exteriorLRMatrixMap ι A))
    (t d e : ℝ) (h1 : ‖O-O₀‖≤d) (h2 : ‖heisenbergTime Q O₀ (-t)-P‖≤e) :
    let E := exteriorLRMatrixMap ι
    let R := E (heisenbergTime Q A t)
    ‖E O*R-R*E O‖≤2*‖A‖*(d+e) := by
  intro E R
  have hPQ := exterior_lr_doubled_local_disjoint_commute hXY hP hA
  have hPA : Commute P A := by
    show P*A=A*P
    apply E.injective
    change E (P*A)=E (A*P)
    rw [map_mul E,map_mul E]
    exact hPQ.eq
  have he := exterior_lr_matrix_map_norm (O*heisenbergTime Q A t-heisenbergTime Q A t*O)
  change ‖E (O*heisenbergTime Q A t-heisenbergTime Q A t*O)‖=_ at he
  rw [map_sub E,map_mul E,map_mul E] at he
  exact he.trans_le (exterior_far_comm_from_inverse_cut hQ O O₀ A P t d e hPA h1 h2)

end TFIMCKG
