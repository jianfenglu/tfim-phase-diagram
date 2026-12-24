module
public import TFIMCKG.ExteriorFarGramMoments
public import TFIMCKG.ModularTanhCut
import all TFIMCKG.ModularTanhCut

/-! Integrate the frequency-shifted gradient commutator against the actual
Gaussian/sech clock, and pass from the original parent to its heat. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

def exteriorFarCLMComm
    (O : EuclideanSpace ℂ (n×n)→L[ℂ] EuclideanSpace ℂ (n×n))
    (left : Bool) : Matrix n n ℂ→L[ℂ]
      (EuclideanSpace ℂ (n×n)→L[ℂ] EuclideanSpace ℂ (n×n)) :=
  let E := exteriorFarMultiplierCLM (n:=n) left
  LinearMap.toContinuousLinearMap
    { toFun := fun A => O*(E A)-(E A)*O
      map_add' := by
        intro X Y
        simp only [map_add,mul_add,add_mul]
        abel
      map_smul' := by
        intro c X
        apply ContinuousLinearMap.ext
        intro w
        simp only [map_smul, ContinuousLinearMap.mul_apply, sub_apply,
          ContinuousLinearMap.smul_apply,smul_sub,RingHom.id_apply] }

theorem exterior_far_clm_comm_apply
    (O : EuclideanSpace ℂ (n×n)→L[ℂ] EuclideanSpace ℂ (n×n))
    (left : Bool) (A : Matrix n n ℂ) :
    exteriorFarCLMComm O left A=O*exteriorMultiplier left A-exteriorMultiplier left A*O := rfl

theorem exterior_far_gradient_comm_of_history {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (O : Matrix (n×n) (n×n) ℂ)
    (d e κ : ℝ) (hd : 0≤d) (he : 0≤e) (hκ : 0≤κ)
    (hH : ∀ left t, ‖exteriorFarCLMComm (Matrix.toEuclideanCLM (𝕜:=ℂ) O) left
      (heisenbergTime Q S t)‖≤d+e*Real.exp (κ*|t|)) (v z : ℝ) :
    ‖exteriorFarMatrixComm O (exteriorFarGradientMatrix Q S v z)‖ ≤
      exteriorFarFrequencyEnvelope z *
        (exteriorFarGaussianZeroth*d+exteriorFarGaussianGrowth κ*e*Real.exp (κ*|v|)) := by
  let D := exteriorFarCLMComm (Matrix.toEuclideanCLM (𝕜:=ℂ) O)
  let b := exteriorFarGaussianZeroth*d+exteriorFarGaussianGrowth κ*e*Real.exp (κ*|v|)
  let A := heisenbergTime Q (gaussianJump Q S z) v
  let B := heisenbergTime Q (gaussianRightEndpoint Q S z) v
  have hl : ‖D true A‖≤b := by
    apply (exterior_far_gaussian_history_transfer hQ S (D true) d e κ hd he hκ (hH true) v z).trans_eq
    unfold b exteriorFarGaussianZeroth exteriorFarGaussianGrowth
    ring
  have hr : ‖D false B‖≤Real.exp (z/2+1/4)*b := by
    apply (exterior_far_gaussian_right_history_transfer hQ S (D false) d e κ hd he hκ
      (hH false) v z).trans_eq
    unfold b exteriorFarGaussianZeroth exteriorFarGaussianGrowth
    ring
  rw [←Matrix.l2_opNorm_toEuclideanCLM,exteriorFarMatrixComm,map_sub,map_mul,map_mul,
    exteriorFarGradientMatrix,StarAlgEquiv.apply_symm_apply,exteriorFarGradientMap]
  have heq :
      (Matrix.toEuclideanCLM (𝕜:=ℂ) O)*(exteriorMultiplier true A-exteriorMultiplier false B)-
      (exteriorMultiplier true A-exteriorMultiplier false B)*(Matrix.toEuclideanCLM (𝕜:=ℂ) O)=
        D true A-D false B := by
    simp only [D,exterior_far_clm_comm_apply,mul_sub,sub_mul]
    abel
  rw [heq]
  apply ((norm_sub_le ..).trans (add_le_add hl hr)).trans_eq
  unfold exteriorFarFrequencyEnvelope
  ring

def exteriorFarGaussianClock (κ : ℝ) (d e : ℝ) : ℝ :=
  exteriorFarGaussianZeroth*d*(∫ v : ℝ,gaussianParentTimeWeight v)+
    exteriorFarGaussianGrowth κ*e*sechExpMoment κ

def exteriorFarFrequencyMoment : ℝ :=
  ∫ z : ℝ,gaussianWeight z*(exteriorFarFrequencyEnvelope z)^2

theorem exterior_far_gram_comm_of_history {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (O : Matrix (n×n) (n×n) ℂ) (hO : O.IsHermitian)
    (d e κ : ℝ) (hd : 0≤d) (he : 0≤e) (hκ : 0≤κ) (hk : κ<2*Real.pi)
    (hH : ∀ left t, ‖exteriorFarCLMComm (Matrix.toEuclideanCLM (𝕜:=ℂ) O) left
      (heisenbergTime Q S t)‖≤d+e*Real.exp (κ*|t|)) :
    ‖exteriorFarMatrixComm O (exteriorFarIntegratedGram Q S)‖≤
      (2*(exteriorFarGaussianZeroth*‖S‖)*exteriorFarFrequencyMoment)*
        exteriorFarGaussianClock κ d e := by
  let a := exteriorFarGaussianZeroth*‖S‖
  let b (v : ℝ) := exteriorFarGaussianZeroth*d+exteriorFarGaussianGrowth κ*e*Real.exp (κ*|v|)
  let c (z : ℝ) := gaussianWeight z*(exteriorFarFrequencyEnvelope z)^2
  let C := 2*a*(∫ z : ℝ,c z)
  have ha : 0≤a := mul_nonneg exterior_far_gaussian_zeroth_nonneg (norm_nonneg _)
  have hb (v : ℝ) : 0≤b v := by
    unfold b
    have h₀ := exterior_far_gaussian_zeroth_nonneg
    have h₁ := exterior_far_gaussian_growth_nonneg κ
    positivity
  have hc : Integrable c := integrable_gaussianCutFrequency
  obtain ⟨hz,hv⟩ := exterior_far_gram_integrable hQ S
  have hF (v : ℝ) : ‖exteriorFarMatrixComm O (exteriorFarGramAtTime Q S v)‖≤C*b v := by
    unfold exteriorFarGramAtTime exteriorFarGramDensity
    let w := gaussianWeight
    let a' (z : ℝ) := a*exteriorFarFrequencyEnvelope z
    let b' (z : ℝ) := exteriorFarFrequencyEnvelope z*b v
    have heq (z : ℝ) : 2*w z*a' z*b' z=(2*a*b v)*c z := by
      unfold w a' b' c
      ring
    have hi : Integrable (fun z : ℝ=>2*w z*a' z*b' z) := by
      simp_rw [heq]
      exact hc.const_mul _
    have h := exterior_far_comm_weighted_gram_integral_le volume O hO w a' b'
      (exteriorFarGradientMatrix Q S v) (ae_of_all _ fun z=>(gaussianWeight_pos z).le)
      (ae_of_all _ fun z=>exterior_far_gradient_norm hQ S v z)
      (ae_of_all _ fun z=>exterior_far_gradient_comm_of_history hQ S O d e κ hd he hκ hH v z)
      (hz v) hi
    apply h.trans_eq
    simp_rw [heq]
    rw [integral_const_mul]
    unfold C
    ring
  have h₁ := integrable_gaussianParentTimeWeight.const_mul (exteriorFarGaussianZeroth*d)
  have h₂ := (moment_integrable hk).const_mul (exteriorFarGaussianGrowth κ*e)
  have hfactor (v : ℝ) : gaussianParentTimeWeight v*b v =
      (exteriorFarGaussianZeroth*d)*gaussianParentTimeWeight v+
        (exteriorFarGaussianGrowth κ*e)*(gaussianParentTimeWeight v*Real.exp (κ*|v|)) := by
    unfold b
    ring
  have hM : Integrable (fun v : ℝ=>C*(gaussianParentTimeWeight v*b v)) := by
    simp_rw [hfactor]
    exact (h₁.add h₂).const_mul C
  have hpt : ∀ᵐ v : ℝ, ‖exteriorFarMatrixComm O
      (gaussianParentTimeWeight v • exteriorFarGramAtTime Q S v)‖ ≤ C*(gaussianParentTimeWeight v*b v) := by
    apply ae_of_all
    intro v
    have hh : exteriorFarMatrixComm O (gaussianParentTimeWeight v • exteriorFarGramAtTime Q S v)=
        gaussianParentTimeWeight v • exteriorFarMatrixComm O (exteriorFarGramAtTime Q S v) := by
      simp only [exteriorFarMatrixComm,mul_smul_comm,smul_mul_assoc,smul_sub]
    rw [hh,norm_smul,Real.norm_eq_abs,abs_of_nonneg (gaussianParentTimeWeight_pos v).le]
    exact (mul_le_mul_of_nonneg_left (hF v) (gaussianParentTimeWeight_pos v).le).trans_eq (by ring)
  unfold exteriorFarIntegratedGram
  apply (exterior_far_comm_integral_le volume O _ _ hv hM hpt).trans_eq
  simp_rw [hfactor]
  rw [integral_const_mul,integral_add h₁ h₂,integral_const_mul,integral_const_mul] <;> rfl

/-- Regional heat commutator for the very same finite proposal sampler.
The only locality inputs are the two undressed real-time histories, for each
proposal; the Hamiltonian norm never enters the conclusion. -/
theorem exterior_far_actual_regional_heat_of_history {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀ a,(p a).IsHermitian) (hn : ∀ a,‖p a‖≤1)
    (O : Matrix (n×n) (n×n) ℂ) (hO : O.IsHermitian)
    (d e : j→ℝ) (κ t : ℝ) (hd : ∀ a,0≤d a) (he : ∀ a,0≤e a)
    (hκ : 0≤κ) (hk : κ<2*Real.pi) (ht : 0≤t)
    (hH : ∀ a left v, ‖exteriorFarCLMComm (Matrix.toEuclideanCLM (𝕜:=ℂ) O) left
      (heisenbergTime Q (p a) v)‖≤d a+e a*Real.exp (κ*|v|)) :
    let A := Matrix.toEuclideanCLM (𝕜:=ℂ) O
    let P := exteriorDoubledHeatEuclidean hQ p t
    ‖A*P-P*A‖≤t*(∑ a,(2*(exteriorFarGaussianZeroth*‖p a‖)*exteriorFarFrequencyMoment)*
      exteriorFarGaussianClock κ (d a) (e a)) := by
  intro A P
  apply exterior_far_regional_heat_commutator hQ p hp hn A t _ ht
  let G := (gaussianVectorGenerator hQ p).toContinuousLinearMap
  change ‖G*A-A*G‖≤_
  have hG : Matrix.toEuclideanCLM (𝕜:=ℂ) (exteriorParentEuclideanMatrix hQ p)=-G := by
    apply ContinuousLinearMap.ext
    intro w
    change transportHeatAction (transportEuclideanMatrix (-gaussianVectorGenerator hQ p)) w =
      -(gaussianVectorGenerator hQ p w)
    exact transportEuclideanMatrix_action _ _
  let H := exteriorParentEuclideanMatrix hQ p
  have heq : G*A-A*G=Matrix.toEuclideanCLM (𝕜:=ℂ) (exteriorFarMatrixComm O H) := by
    simp only [exteriorFarMatrixComm,map_sub,map_mul,H,hG]
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.mul_apply,sub_apply,ContinuousLinearMap.neg_apply,map_neg]
    abel
  rw [heq,Matrix.l2_opNorm_toEuclideanCLM]
  have he' : H=∑ a,exteriorFarIntegratedGram Q (p a) :=
    exterior_far_parent_eq_integrated_grams hQ p hp
  rw [he']
  unfold exteriorFarMatrixComm
  rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
    exterior_far_gram_comm_of_history hQ (p a) O hO (d a) (e a) κ
      (hd a) (he a) hκ hk (hH a))

end TFIMCKG
