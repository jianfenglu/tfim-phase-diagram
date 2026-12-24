module
public import TFIMCKG.PhysicalSemigroupTraceDual

/-! Contractivity and a three-state estimate for the true physical
joint-input trace norm. These statements include nonfaithful inputs. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

omit [Nonempty n] in
theorem matrixTraceNorm_triangle (A B C : Matrix n n ℂ) :
    matrixTraceNorm (A-C)≤matrixTraceNorm (A-B)+matrixTraceNorm (B-C) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro X
  change ‖(X*(A-C)).trace‖≤(matrixTraceNorm (A-B)+matrixTraceNorm (B-C))*‖X‖
  rw [show A-C=(A-B)+(B-C) by abel,mul_add,Matrix.trace_add]
  exact (norm_add_le _ _).trans ((add_le_add (norm_trace_mul_le_opNorm_mul_traceNorm X (A-B))
    (norm_trace_mul_le_opNorm_mul_traceNorm X (B-C))).trans_eq (by ring))

omit [Nonempty n] in
theorem matrixTraceNorm_sub_comm (A B : Matrix n n ℂ) : matrixTraceNorm (A-B)=matrixTraceNorm (B-A) := by
  let F (X : Matrix n n ℂ) := ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulRight ℂ X)).toContinuousLinearMap
  have h : F (A-B) = -F (B-A) := by ext X;change (X*(A-B)).trace= -(X*(B-A)).trace;simp [mul_sub,Matrix.trace_sub]
  change ‖F (A-B)‖=‖F (B-A)‖
  rw [h,norm_neg]

theorem gaussianStateEvolution_trace_norm_contractive {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (t : ℝ) (ht : 0≤t) (ρ : Matrix n n ℂ) :
    matrixTraceNorm (gaussianStateEvolution hQ p t ρ)≤matrixTraceNorm ρ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro A
  change ‖(A*gaussianStateEvolution hQ p t ρ).trace‖≤matrixTraceNorm ρ*‖A‖
  rw [gaussianStateEvolution_trace_dual hQ p hp t A ρ,mul_comm (matrixTraceNorm ρ)]
  let T := NormedSpace.exp (t • (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap)
  have hT : ‖T A‖≤‖A‖ := (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (gaussianRegionalSemigroup_norm_le hQ p hp t ht))
  exact (norm_trace_mul_le_opNorm_mul_traceNorm (T A) ρ).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))

theorem gaussianStateEvolution_return_nearby {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (t : ℝ) (ht : 0≤t) (ρ γ : Matrix n n ℂ) :
    let T := gaussianStateEvolution hQ p t
    matrixTraceNorm (T ρ-ρ)≤2*matrixTraceNorm (ρ-γ)+matrixTraceNorm (T γ-γ) := by
  intro T
  have hc : matrixTraceNorm (T ρ-T γ)≤matrixTraceNorm (ρ-γ) := by
    rw [←map_sub];exact gaussianStateEvolution_trace_norm_contractive hQ p hp t ht _
  have h := (matrixTraceNorm_triangle (T ρ) (T γ) ρ).trans (add_le_add hc (matrixTraceNorm_triangle (T γ) γ ρ))
  rw [matrixTraceNorm_sub_comm γ ρ] at h
  exact h.trans_eq (by ring)

end TFIMCKG
