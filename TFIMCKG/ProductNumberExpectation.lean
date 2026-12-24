module
public import TFIMCKG.ProductTransportNumber

/-! Identification of the transported counting form with the expectation
of the sum of the genuine one-site excitation projectors. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators
variable {L : ℕ} {n : Type*} [Fintype n]

def excitationSiteProjector (x : Site L) :
    Matrix (ExcConfig (Site L)) (ExcConfig (Site L)) ℂ :=
  Matrix.diagonal (fun z=>if z x≠0 then 1 else 0)

theorem excitationSiteProjector_idempotent (x : Site L) :
    excitationSiteProjector x*excitationSiteProjector x=excitationSiteProjector x := by
  classical
  rw [excitationSiteProjector, Matrix.diagonal_mul_diagonal]
  congr 1;funext z
  by_cases h : z x=0 <;> simp [h]

theorem excitationSiteProjector_hermitian (x : Site L) : (excitationSiteProjector x).IsHermitian := by
  classical
  rw [excitationSiteProjector,Matrix.isHermitian_diagonal_iff]
  intro z
  by_cases h : z x=0 <;> simp [h]

theorem excitationNumberMatrix_eq_diagonal :
    ∑x : Site L,excitationSiteProjector x=
      Matrix.diagonal (fun z : ExcConfig (Site L)=>((excitationSites z).card : ℂ)) := by
  classical
  ext i j
  by_cases h:i=j
  · subst j;simp only [Matrix.sum_apply,excitationSiteProjector,Matrix.diagonal_apply_eq,Finset.sum_boole,excitationSites]
  · simp [Matrix.sum_apply,excitationSiteProjector,h]

/-- Conjugate of the sum of on-site projections, now acting on physical
vectorized matrices rather than excitation coefficients. -/
def transportedNumberOperator (W : EuclideanSpace ℂ (ExcConfig (Site L)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (n×n)) :
    Module.End ℂ (EuclideanSpace ℂ (n×n)) :=
  W.toLinearEquiv.conj (Matrix.toEuclideanLin (∑x : Site L,excitationSiteProjector x))

theorem excitationTransportedNumber_eq_expectation
    (W : EuclideanSpace ℂ (ExcConfig (Site L)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (n×n)) (Y : Matrix n n ℂ) :
    excitationTransportedNumber W Y=
      (inner ℂ (gaussianVectorizeEquiv n Y) (transportedNumberOperator W (gaussianVectorizeEquiv n Y))).re := by
  let v := W.symm (gaussianVectorizeEquiv n Y)
  have hy : W v=gaussianVectorizeEquiv n Y := W.apply_symm_apply _
  have h : inner ℂ (gaussianVectorizeEquiv n Y) (transportedNumberOperator W (gaussianVectorizeEquiv n Y))=
      inner ℂ v (Matrix.toEuclideanLin (∑x : Site L,excitationSiteProjector x) v) := by
    rw [transportedNumberOperator,LinearEquiv.conj_apply_apply]
    change inner ℂ (gaussianVectorizeEquiv n Y) (W (Matrix.toEuclideanLin _ v))=_
    conv_lhs=>lhs;rw [←hy]
    exact W.inner_map_map _ _
  rw [h,excitationNumberMatrix_eq_diagonal,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toEuclideanLin,Matrix.ofLp_toLpLin,Matrix.toLin'_apply,Matrix.mulVec_diagonal,
    dotProduct,Complex.re_sum]
  apply Finset.sum_congr rfl;intro i _
  change ((excitationSites i).card:ℝ)*‖v i‖^2=
    ((((excitationSites i).card:ℂ)*v i)*star (v i)).re
  rw [mul_assoc,show v i*star (v i)=(‖v i‖^2:ℝ) by rw [←starRingEnd_apply,Complex.mul_conj',Complex.ofReal_pow]]
  norm_cast

end TFIMCKG
