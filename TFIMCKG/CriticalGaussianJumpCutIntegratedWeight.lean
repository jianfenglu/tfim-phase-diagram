module
public import TFIMCKG.CriticalGaussianJumpLocalCutEstimate
public import TFIMCKG.ExteriorFarGramMoments

/-! Integrability and volume-free exponential decay of the weighted
physical two-ended jump error. The bound is for the product of norms
needed in the auxiliary dissipator, not for a parent quadratic form. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

section Generic
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem criticalGaussianParentJumpCLM_eq_farGradient (Q S : Matrix n n ℂ) (v z : ℝ) :
    criticalGaussianParentJumpCLM Q S v z = exteriorFarGradientMap Q S v z := by
  apply ContinuousLinearMap.ext
  intro U
  obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv n).surjective U
  rw [criticalGaussianParentJumpCLM_vec]
  have h := exterior_far_gradient_action Q S Y v z
  simpa only [exteriorFarGradientMatrix,StarAlgEquiv.apply_symm_apply] using h.symm

theorem criticalGaussianParentJumpCLM_jointContinuous {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) :
    Continuous (fun a : ℝ×ℝ => criticalGaussianParentJumpCLM Q S a.1 a.2) := by
  simp_rw [criticalGaussianParentJumpCLM_eq_farGradient]
  have hJ := continuous_gaussianJump_frequency hQ S
  have hR : Continuous (gaussianRightEndpoint Q S) := by
    unfold gaussianRightEndpoint
    fun_prop
  have hm (left : Bool) : Continuous (exteriorMultiplier (n:=n) left) :=
    (exteriorFarMultiplierCLM left).continuous
  unfold exteriorFarGradientMap heisenbergTime
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  fun_prop

def criticalGaussianJumpCutProduct (Q H S : Matrix n n ℂ) (v z : ℝ) : ℝ :=
  (‖criticalGaussianParentJumpCLM Q S v z‖+‖criticalGaussianParentJumpCLM H S v z‖) *
  ‖criticalGaussianParentJumpCLM Q S v z-criticalGaussianParentJumpCLM H S v z‖

omit [Nonempty n] in
theorem criticalGaussianJumpCutProduct_pos (Q H S : Matrix n n ℂ) (v z : ℝ) :
    0≤criticalGaussianJumpCutProduct Q H S v z := by
  unfold criticalGaussianJumpCutProduct
  positivity

theorem criticalGaussianJumpCutProduct_integrable
    {Q H : Matrix n n ℂ} (hQ : Q.IsHermitian) (hH : H.IsHermitian) (S : Matrix n n ℂ)
    {B : ℝ} (hB : 0≤B)
    (h1 : ∀ v z, ‖criticalGaussianParentJumpCLM Q S v z‖≤B*(1+Real.exp (z/2+1/4)))
    (h2 : ∀ v z, ‖criticalGaussianParentJumpCLM H S v z‖≤B*(1+Real.exp (z/2+1/4))) :
    (∀ v, Integrable (fun z=>gaussianWeight z*criticalGaussianJumpCutProduct Q H S v z)) ∧
    Integrable (fun v=>gaussianParentTimeWeight v *
      ∫ z, gaussianWeight z*criticalGaussianJumpCutProduct Q H S v z) := by
  let c (z : ℝ) := (4*B^2)*(gaussianWeight z*(1+Real.exp (z/2+1/4))^2)
  have hc : Integrable c := integrable_gaussianCutFrequency.const_mul _
  let f (v z : ℝ) := gaussianWeight z * criticalGaussianJumpCutProduct Q H S v z
  have hX := criticalGaussianParentJumpCLM_jointContinuous hQ S
  have hY := criticalGaussianParentJumpCLM_jointContinuous hH S
  have hW : Continuous gaussianWeight := by unfold gaussianWeight; fun_prop
  have hfc : Continuous (fun q : ℝ×ℝ=>f q.1 q.2) := by
    unfold f criticalGaussianJumpCutProduct
    exact (hW.comp continuous_snd).mul ((hX.norm.add hY.norm).mul (hX.sub hY).norm)
  have hb (v z : ℝ) : ‖f v z‖≤c z := by
    let U := criticalGaussianParentJumpCLM Q S v z
    let V := criticalGaussianParentJumpCLM H S v z
    let M := B*(1+Real.exp (z/2+1/4))
    have hM : 0≤M := mul_nonneg hB (by positivity)
    have ha : ‖U‖+‖V‖≤2*M := by
      have e := add_le_add (h1 v z) (h2 v z)
      change ‖U‖ + ‖V‖ ≤ M+M at e
      linarith only [e]
    have hd : ‖U-V‖≤2*M := (norm_sub_le U V).trans ha
    have hp := mul_le_mul ha hd (norm_nonneg _) (mul_nonneg (by norm_num : 0≤(2:ℝ)) hM)
    change ‖gaussianWeight z * ((‖U‖+‖V‖)*‖U-V‖)‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gaussianWeight_pos z).le (mul_nonneg (add_nonneg (norm_nonneg U) (norm_nonneg V)) (norm_nonneg (U-V))))]
    exact (mul_le_mul_of_nonneg_left hp (gaussianWeight_pos _).le).trans_eq (by
      dsimp [c,M]
      ring)
  have hz (v : ℝ) : Integrable (f v) :=
    hc.mono' (hfc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ (hb v))
  refine ⟨hz, ?_⟩
  have hp : Continuous (fun v=>∫ z, f v z) := by
    exact continuous_of_dominated (bound:=c) (fun v=>(hz v).aestronglyMeasurable)
      (fun v=>ae_of_all _ (hb v)) hc (ae_of_all _ fun z=>
        hfc.comp (continuous_id.prodMk continuous_const))
  have hib (v : ℝ) : ‖∫ z, f v z‖≤∫ z, c z :=
    norm_integral_le_of_norm_le hc (ae_of_all _ (hb v))
  simpa only [f,smul_eq_mul,Pi.mul_def] using
    integrable_gaussianParentTimeWeight.smul_bdd (∫ z,c z) hp.aestronglyMeasurable
      (ae_of_all _ hib)
end Generic

def tfimCriticalWeightedJumpCutError (L : ℕ) (b : Boundary) (K g : ℝ)
    (i : Site L) (r : ℕ) (a : Fin 3) : ℝ :=
  ∫ v : ℝ, gaussianParentTimeWeight v * ∫ z : ℝ, gaussianWeight z *
    criticalGaussianJumpCutProduct (hamiltonian L b K g)
      (spinInteriorHamiltonian (bonds L b) (spinLightConeBall b i r) K g) (pauliProposals L (i,a)) v z

theorem tfimCriticalWeightedJumpCutError_exp (K g : ℝ) :
    ∃ C θ : ℝ,0≤C ∧ 0<θ ∧
      ∀ (L : ℕ) (b : Boundary) (i : Site L) (r : ℕ), 0<r → ∀ (a : Fin 3),
        tfimCriticalWeightedJumpCutError L b K g i r a ≤ C*Real.exp (-θ*(r:ℝ)) := by
  obtain ⟨B,D,ν,hB,hD,hν,hCut⟩ := tfimCriticalDarkJump_cut_pointwise K g
  let θ := Real.pi/(Real.pi+ν)
  let F := ∫ z : ℝ,gaussianWeight z*(1+Real.exp (z/2+1/4))^2
  let T := ∫ v : ℝ, 2*Real.exp (-(2*Real.pi-θ*ν)*|v|)
  have hden : 0<Real.pi+ν := add_pos_of_pos_of_nonneg Real.pi_pos hν
  have hp : 0<θ := div_pos Real.pi_pos hden
  have hle : θ≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hvel : θ*ν<2*Real.pi := by
    dsimp [θ]
    rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
    nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le hν]
  have hF : 0≤F := integral_nonneg fun _=>mul_nonneg (gaussianWeight_pos _).le (sq_nonneg _)
  have hT : 0≤T := integral_nonneg fun _=>by positivity
  refine ⟨2*B*D*F*T*Real.exp θ,θ,by positivity,hp,?_⟩
  intro L b i r hr a
  let Q := hamiltonian L b K g
  let H := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b i r) K g
  let S := pauliProposals L (i,a)
  let f := criticalGaussianJumpCutProduct Q H S
  have hQ := hamiltonian_isHermitian L b K g
  have hH := isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b i r) K g
  have h1 (v z : ℝ) : ‖criticalGaussianParentJumpCLM Q S v z‖≤B*(1+Real.exp (z/2+1/4)) :=
    (hCut L b i r hr a v z).1
  have h2 (v z : ℝ) : ‖criticalGaussianParentJumpCLM H S v z‖≤B*(1+Real.exp (z/2+1/4)) :=
    (hCut L b i r hr a v z).2.1
  obtain ⟨hz,hv⟩ := criticalGaussianJumpCutProduct_integrable hQ hH S hB h1 h2
  have hf (v z : ℝ) : 0≤f v z := criticalGaussianJumpCutProduct_pos _ _ _ _ _
  have hpnt (v z : ℝ) : |f v z-0|≤(2*B*D)*(1+Real.exp (z/2+1/4))^2*
      min 1 (Real.exp (-((r:ℝ)-1)+ν*|v|)) := by
    rw [sub_zero,abs_of_nonneg (hf v z)]
    unfold f criticalGaussianJumpCutProduct
    have hδ := (hCut L b i r hr a v z).2.2
    change ‖criticalGaussianParentJumpCLM Q S v z-criticalGaussianParentJumpCLM H S v z‖ ≤ _ at hδ
    convert mul_le_mul (add_le_add (h1 v z) (h2 v z)) hδ
      (norm_nonneg _) (by positivity : 0≤B*(1+Real.exp (z/2+1/4))+B*(1+Real.exp (z/2+1/4))) using 1
    ring
  have he := gaussianCut_integrated_bound f (fun _ _=>0)
    (A:=2*B*D) (x:=((r:ℝ)-1)) (θ:=θ) (ν:=ν)
    (by positivity) hp.le hle hvel hz
    (by intro v; simp) hv (by simp) hpnt
  have hnon : 0≤∫ v, gaussianParentTimeWeight v*∫ z, gaussianWeight z*f v z :=
    integral_nonneg fun v=>mul_nonneg (gaussianParentTimeWeight_pos _).le
      (integral_nonneg fun z=>mul_nonneg (gaussianWeight_pos _).le (hf v z))
  simp only [mul_zero,integral_zero,sub_zero,abs_of_nonneg hnon] at he
  change (∫ v, gaussianParentTimeWeight v*∫ z, gaussianWeight z*f v z)≤_
  refine he.trans_eq ?_
  change (2*B*D)*F*(T*Real.exp (-θ*((r:ℝ)-1)))=_
  rw [show -θ*((r:ℝ)-1)=θ+(-θ*(r:ℝ)) by ring,Real.exp_add]
  ring

end TFIMCKG
