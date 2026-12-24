module
public import TFIMCKG.ExteriorFarGramCommutator
public import TFIMCKG.ExteriorThermalCutFactors
public import TFIMCKG.GaussianTrace
public import TFIMCKG.GaussianCutOperatorNorm

/-! The actual integrated two-ended Gram as a matrix on the precise
column-first Hilbert–Schmidt register, rather than a comparison of forms. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

def exteriorFarGradientMap (Q S : Matrix n n ℂ) (v z : ℝ) :
    EuclideanSpace ℂ (n×n) →L[ℂ] EuclideanSpace ℂ (n×n) :=
  exteriorMultiplier true (heisenbergTime Q (gaussianJump Q S z) v) -
    exteriorMultiplier false (heisenbergTime Q (gaussianRightEndpoint Q S z) v)

def exteriorFarGradientMatrix (Q S : Matrix n n ℂ) (v z : ℝ) : Matrix (n×n) (n×n) ℂ :=
  (Matrix.toEuclideanCLM (𝕜:=ℂ)).symm (exteriorFarGradientMap Q S v z)

def exteriorFarGramDensity (Q S : Matrix n n ℂ) (v z : ℝ) : Matrix (n×n) (n×n) ℂ :=
  let A := exteriorFarGradientMatrix Q S v z
  gaussianWeight z • (Aᴴ*A)

def exteriorFarGramAtTime (Q S : Matrix n n ℂ) (v : ℝ) : Matrix (n×n) (n×n) ℂ :=
  ∫ z : ℝ, exteriorFarGramDensity Q S v z

def exteriorFarIntegratedGram (Q S : Matrix n n ℂ) : Matrix (n×n) (n×n) ℂ :=
  ∫ v : ℝ, gaussianParentTimeWeight v • exteriorFarGramAtTime Q S v

theorem exterior_far_gradient_action (Q S Y : Matrix n n ℂ) (v z : ℝ) :
    Matrix.toEuclideanCLM (𝕜:=ℂ) (exteriorFarGradientMatrix Q S v z)
      (gaussianVectorizeEquiv n Y)=gaussianVectorizeEquiv n (gaussianParentGradient Q S v z Y) := by
  rw [exteriorFarGradientMatrix, StarAlgEquiv.apply_symm_apply]
  unfold exteriorFarGradientMap gaussianParentGradient
  rw [sub_apply,exteriorMultiplier_apply,exteriorMultiplier_apply,map_sub] <;> rfl

private theorem exterior_far_gram_density_hermitian (Q S : Matrix n n ℂ) (v z : ℝ) :
    (exteriorFarGramDensity Q S v z).IsHermitian := by
  unfold Matrix.IsHermitian exteriorFarGramDensity
  simp [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul]

private theorem exterior_far_gram_star_integral (F : ℝ → Matrix (n×n) (n×n) ℂ) :
    (∫ z, F z)ᴴ = ∫ z, (F z)ᴴ := by
  let E : Matrix (n×n) (n×n) ℂ ≃ₗ[ℝ] Matrix (n×n) (n×n) ℂ :=
    { Matrix.conjTransposeAddEquiv (n×n) (n×n) ℂ with
      map_smul' := by
        intro r M
        exact (Matrix.conjTranspose_smul ..).trans (by simp) }
  exact (E.toContinuousLinearEquiv.integral_comp_comm F).symm

theorem exterior_far_integrated_gram_hermitian (Q S : Matrix n n ℂ) :
    (exteriorFarIntegratedGram Q S).IsHermitian := by
  unfold Matrix.IsHermitian exteriorFarIntegratedGram
  rw [exterior_far_gram_star_integral]
  apply integral_congr_ae
  apply ae_of_all
  intro v
  have hi : (exteriorFarGramAtTime Q S v)ᴴ = exteriorFarGramAtTime Q S v := by
    unfold exteriorFarGramAtTime
    rw [exterior_far_gram_star_integral]
    exact integral_congr_ae (ae_of_all _ fun z => (exterior_far_gram_density_hermitian Q S v z).eq)
  change (gaussianParentTimeWeight v • exteriorFarGramAtTime Q S v)ᴴ = _
  rw [Matrix.conjTranspose_smul, hi] <;> simp

private def exteriorFarGramPair (u : EuclideanSpace ℂ (n×n)) : Matrix (n×n) (n×n) ℂ→L[ℝ]ℝ :=
  Complex.reCLM.comp (((innerSL ℂ u).comp
    ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (n×n)) u).comp
      (Matrix.toEuclideanCLM (𝕜:=ℂ )).toAlgEquiv.toLinearMap.toContinuousLinearMap)).restrictScalars ℝ)

theorem exterior_far_integrated_gram_form (Q S Y : Matrix n n ℂ)
    (hz : ∀ v, Integrable (exteriorFarGramDensity Q S v))
    (hv : Integrable (fun v : ℝ => gaussianParentTimeWeight v • exteriorFarGramAtTime Q S v)) :
    let u := gaussianVectorizeEquiv n Y
    (inner ℂ u (Matrix.toEuclideanCLM (𝕜:=ℂ) (exteriorFarIntegratedGram Q S) u)).re =
      gaussianParentProposalForm Q S Y := by
  intro u
  let T := exteriorFarGramPair u
  change T (∫ v : ℝ, gaussianParentTimeWeight v • exteriorFarGramAtTime Q S v)=_
  rw [←T.integral_comp_comm hv]
  unfold gaussianParentProposalForm
  apply integral_congr_ae
  apply ae_of_all
  intro v
  change T (gaussianParentTimeWeight v • exteriorFarGramAtTime Q S v) = _
  rw [map_smul,smul_eq_mul,exteriorFarGramAtTime,←T.integral_comp_comm (hz v)]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro z
  let A := exteriorFarGradientMatrix Q S v z
  let B := Matrix.toEuclideanCLM (𝕜:=ℂ) A
  change T (gaussianWeight z • (Aᴴ*A)) = _
  rw [map_smul,smul_eq_mul]
  congr 1
  change (inner ℂ u (Matrix.toEuclideanCLM (𝕜:=ℂ) (star A * A) u)).re =
    gaussianHSNormSq _
  rw [map_mul,map_star]
  change (inner ℂ u (B.adjoint (B u))).re=_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change RCLike.re (inner ℂ (B u) (B u))=_
  rw [←norm_sq_eq_re_inner (𝕜:=ℂ)]
  change ‖(Matrix.toEuclideanCLM (𝕜:=ℂ) (exteriorFarGradientMatrix Q S v z))
    (gaussianVectorizeEquiv n Y)‖^2=_
  rw [exterior_far_gradient_action,gaussianVectorize_norm_sq]

/-- No replacement sampler: the full regional parent matrix equals the
sum of the canonical integrated gradient Grams. The premises concern only
integrability of the matrix-valued density, discharged by Gaussian moments. -/
theorem exterior_far_parent_eq_integrated_grams_of_integrable
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : j→Matrix n n ℂ)
    (hp : ∀ a,(p a).IsHermitian)
    (hz : ∀ a v, Integrable (exteriorFarGramDensity Q (p a) v))
    (hv : ∀ a, Integrable (fun v : ℝ => gaussianParentTimeWeight v •
      exteriorFarGramAtTime Q (p a) v)) :
    exteriorParentEuclideanMatrix hQ p = ∑ a, exteriorFarIntegratedGram Q (p a) := by
  let A := Matrix.toEuclideanCLM (𝕜:=ℂ) (exteriorParentEuclideanMatrix hQ p)
  let B := Matrix.toEuclideanCLM (𝕜:=ℂ) (∑ a, exteriorFarIntegratedGram Q (p a))
  have hA : A.toLinearMap.IsSymmetric := by
    intro x y
    change inner ℂ (transportHeatAction (exteriorParentEuclideanMatrix hQ p) x) y =
      inner ℂ x (transportHeatAction (exteriorParentEuclideanMatrix hQ p) y)
    unfold exteriorParentEuclideanMatrix
    rw [transportEuclideanMatrix_action,transportEuclideanMatrix_action]
    change inner ℂ (-(gaussianVectorGenerator hQ p x)) y =
      inner ℂ x (-(gaussianVectorGenerator hQ p y))
    rw [inner_neg_left,inner_neg_right,gaussianVectorGenerator_isSymmetric hQ p hp]
  have hB' : IsSelfAdjoint B := by
    change star (Matrix.toEuclideanCLM (𝕜:=ℂ) (∑ a, exteriorFarIntegratedGram Q (p a))) = _
    rw [←map_star]
    congr 1
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun a _ => (exterior_far_integrated_gram_hermitian Q (p a)).eq)
  have hB : B.toLinearMap.IsSymmetric := hB'.isSymmetric
  have hzero : ‖A-B‖≤0 := by
    apply cut_norm_le_of_abs_form (A-B) (hA.sub hB) le_rfl
    intro v
    obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv n).surjective v
    let u := gaussianVectorizeEquiv n Y
    have hl : (inner ℂ u (A u)).re=gaussianParentForm Q p Y := by
      rw [←exterior_parent_vector_energy hQ p hp Y]
      change (inner ℂ u (transportHeatAction _ u)).re = _
      rw [transportHeatEnergy,transportHeatAction,EuclideanSpace.inner_eq_star_dotProduct,
        WithLp.ofLp_toLp,dotProduct_comm]
    have hr : (inner ℂ u (B u)).re=gaussianParentForm Q p Y := by
      unfold B gaussianParentForm
      rw [map_sum,sum_apply,inner_sum,Complex.re_sum]
      exact Finset.sum_congr rfl (fun a _ =>
        exterior_far_integrated_gram_form Q (p a) Y (hz a) (hv a))
    change |(inner ℂ u ((A-B) u)).re|≤_
    rw [sub_apply,inner_sub_right,Complex.sub_re,hl,hr,sub_self,abs_zero,zero_mul]
  exact (Matrix.toEuclideanCLM (𝕜:=ℂ)).injective
    (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))))

end TFIMCKG
