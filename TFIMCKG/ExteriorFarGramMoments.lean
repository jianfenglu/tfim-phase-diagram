module
public import TFIMCKG.ExteriorFarGramIdentity
public import TFIMCKG.ExteriorFarGaussianHistory
public import TFIMCKG.GaussianCutWeights
import all TFIMCKG.GaussianCutFilter
import all TFIMCKG.GaussianLocalParent

/-! The Gaussian Gram equality needs no analytical assumptions beyond a
finite Hermitian Hamiltonian. The domination is by the square of the
literal frequency-shift factor, with the exact Gaussian weight. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

/-- Both regular multiplication actions are continuous and complex linear
in the operator being multiplied. -/
def exteriorFarMultiplierCLM (left : Bool) : Matrix n n ℂ →L[ℂ]
    (EuclideanSpace ℂ (n×n) →L[ℂ] EuclideanSpace ℂ (n×n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := exteriorMultiplier left
      map_add' := by
        intro X Y
        apply ContinuousLinearMap.ext
        intro w
        obtain ⟨W,rfl⟩ := (gaussianVectorizeEquiv n).surjective w
        change exteriorMultiplier left (X+Y) (gaussianVectorizeEquiv n W) =
          exteriorMultiplier left X (gaussianVectorizeEquiv n W)+
          exteriorMultiplier left Y (gaussianVectorizeEquiv n W)
        rw [exteriorMultiplier_apply,exteriorMultiplier_apply,exteriorMultiplier_apply]
        cases left <;> simp [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by
        intro c X
        apply ContinuousLinearMap.ext
        intro w
        obtain ⟨W,rfl⟩ := (gaussianVectorizeEquiv n).surjective w
        change exteriorMultiplier left (c • X) (gaussianVectorizeEquiv n W) =
          c • exteriorMultiplier left X (gaussianVectorizeEquiv n W)
        rw [exteriorMultiplier_apply,exteriorMultiplier_apply]
        cases left <;> simp [Matrix.mul_smul,Matrix.smul_mul] }

def exteriorFarGaussianZeroth : ℝ :=
  ‖(gaussianNormalization:ℂ)‖*(∫ t : ℝ,Real.exp (-t^2))

def exteriorFarGaussianGrowth (κ : ℝ) : ℝ :=
  ‖(gaussianNormalization:ℂ)‖*(∫ t : ℝ,Real.exp (-t^2)*Real.exp (κ*|t|))

def exteriorFarFrequencyEnvelope (z : ℝ) : ℝ := 1+Real.exp (z/2+1/4)

theorem exterior_far_gaussian_zeroth_nonneg : 0≤exteriorFarGaussianZeroth := by
  exact mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)

theorem exterior_far_gaussian_growth_nonneg (κ : ℝ) :
    0≤exteriorFarGaussianGrowth κ := by
  exact mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => mul_nonneg
    (Real.exp_pos _).le (Real.exp_pos _).le)

theorem exterior_far_frequency_envelope_nonneg (z : ℝ) : 0≤exteriorFarFrequencyEnvelope z := by
  unfold exteriorFarFrequencyEnvelope
  positivity

theorem exterior_far_left_endpoint_norm {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (v z : ℝ) :
    ‖heisenbergTime Q (gaussianJump Q S z) v‖ ≤ exteriorFarGaussianZeroth*‖S‖ := by
  simpa only [exteriorFarGaussianZeroth,mul_assoc,mul_comm,mul_left_comm] using
    (show ‖heisenbergTime Q (gaussianJump Q S z) v‖≤
      (‖(gaussianNormalization:ℂ)‖*‖S‖)*∫ t : ℝ,Real.exp (-t^2)
      from gaussianFiltered_spectral_bound hQ S v z)

private theorem exterior_far_heisenberg_real_smul (Q S : Matrix n n ℂ) (c v : ℝ) :
    heisenbergTime Q (c • S) v = c • heisenbergTime Q S v := by
  unfold heisenbergTime
  rw [mul_smul_comm,smul_mul_assoc]

theorem exterior_far_gradient_norm {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (v z : ℝ) :
    ‖exteriorFarGradientMatrix Q S v z‖ ≤
      (exteriorFarGaussianZeroth*‖S‖)*exteriorFarFrequencyEnvelope z := by
  rw [←Matrix.l2_opNorm_toEuclideanCLM,exteriorFarGradientMatrix,
    StarAlgEquiv.apply_symm_apply,exteriorFarGradientMap]
  have hl := (exterior_multiplier_norm_le true (heisenbergTime Q (gaussianJump Q S z) v)).trans
    (exterior_far_left_endpoint_norm hQ S v z)
  have hr : ‖exteriorMultiplier false (heisenbergTime Q (gaussianRightEndpoint Q S z) v)‖ ≤
      Real.exp (z/2+1/4)*(exteriorFarGaussianZeroth*‖S‖) := by
    apply (exterior_multiplier_norm_le false _).trans
    rw [gaussianRightEndpoint_eq_shift hQ,exterior_far_heisenberg_real_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (exterior_far_left_endpoint_norm hQ S v (z+1)) (Real.exp_pos _).le
  apply (norm_sub_le ..).trans
  apply (add_le_add hl hr).trans_eq
  unfold exteriorFarFrequencyEnvelope
  ring

theorem exterior_far_gram_integrable {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (S : Matrix n n ℂ) :
    (∀ v, Integrable (exteriorFarGramDensity Q S v)) ∧
    Integrable (fun v : ℝ => gaussianParentTimeWeight v • exteriorFarGramAtTime Q S v) := by
  let D := exteriorFarGaussianZeroth*‖S‖
  let c (z : ℝ) := D^2*(gaussianWeight z*(exteriorFarFrequencyEnvelope z)^2)
  have hc : Integrable c := integrable_gaussianCutFrequency.const_mul _
  have hW : Continuous gaussianWeight := by unfold gaussianWeight; fun_prop
  have hJ := continuous_gaussianJump_frequency hQ S
  have hR : Continuous (gaussianRightEndpoint Q S) := by
    unfold gaussianRightEndpoint
    fun_prop
  have hm (left : Bool) : Continuous (exteriorMultiplier (n:=n) left) :=
    (exteriorFarMultiplierCLM left).continuous
  have hmap : Continuous (fun T : EuclideanSpace ℂ (n×n) →L[ℂ] EuclideanSpace ℂ (n×n) =>
      (Matrix.toEuclideanCLM (𝕜:=ℂ)).symm T) :=
    (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=n×n)).symm.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hg₁ (v : ℝ) : Continuous (exteriorFarGramDensity Q S v) := by
    unfold exteriorFarGramDensity exteriorFarGradientMatrix exteriorFarGradientMap heisenbergTime
    fun_prop
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hg₂ (z : ℝ) : Continuous (fun v : ℝ => exteriorFarGramDensity Q S v z) := by
    unfold exteriorFarGramDensity exteriorFarGradientMatrix exteriorFarGradientMap heisenbergTime
    fun_prop
  have hbound (v z : ℝ) : ‖exteriorFarGramDensity Q S v z‖≤c z := by
    let A := exteriorFarGradientMatrix Q S v z
    change ‖gaussianWeight z • (Aᴴ*A)‖≤c z
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (gaussianWeight_pos z).le]
    apply (mul_le_mul_of_nonneg_left (norm_mul_le ..) (gaussianWeight_pos z).le).trans
    rw [Matrix.l2_opNorm_conjTranspose,←pow_two]
    have hn := exterior_far_gradient_norm hQ S v z
    change ‖A‖≤D*exteriorFarFrequencyEnvelope z at hn
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    apply (mul_le_mul_of_nonneg_left hs (gaussianWeight_pos z).le).trans_eq
    unfold c
    ring
  have hz (v : ℝ) : Integrable (exteriorFarGramDensity Q S v) :=
    hc.mono' (hg₁ v).aestronglyMeasurable (ae_of_all _ (hbound v))
  refine ⟨hz,?_⟩
  have hp : Continuous (exteriorFarGramAtTime Q S) := by
    unfold exteriorFarGramAtTime
    exact continuous_of_dominated (bound := c) (fun v => (hz v).aestronglyMeasurable)
      (fun v => ae_of_all _ (hbound v)) hc (ae_of_all _ hg₂)
  have hib : ∀ v, ‖exteriorFarGramAtTime Q S v‖ ≤ ∫ z, c z :=
    fun v => norm_integral_le_of_norm_le hc (ae_of_all _ (hbound v))
  exact integrable_gaussianParentTimeWeight.smul_bdd (∫ z, c z)
    hp.aestronglyMeasurable (ae_of_all _ hib)

/-- Unconditional exact bridge, for the original finite physical family. -/
theorem exterior_far_parent_eq_integrated_grams {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀ a,(p a).IsHermitian) :
    exteriorParentEuclideanMatrix hQ p = ∑ a, exteriorFarIntegratedGram Q (p a) :=
  exterior_far_parent_eq_integrated_grams_of_integrable hQ p hp
    (fun a => (exterior_far_gram_integrable hQ (p a)).1)
    (fun a => (exterior_far_gram_integrable hQ (p a)).2)

end TFIMCKG
