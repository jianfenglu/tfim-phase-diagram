module
public import TFIMCKG.ExteriorImaginaryTimeGrowth
public import TFIMCKG.GaussianJumpCommutant
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Literal volume-uniform exponential tails and normalized frequency
truncation for any actual one-site TFIM proposal. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

def exteriorProposalRadius (K g : ℝ) : ℝ := (1+20*max |K| |g|)⁻¹

theorem exteriorProposalRadius_pos (K g : ℝ) : 0<exteriorProposalRadius K g := by
  unfold exteriorProposalRadius
  exact inv_pos.mpr (by positivity)

theorem exterior_tfim_exponential_proposal_tail (L : ℕ) (b : Boundary) (K g : ℝ)
    (x : Site L) (A : SpinCutMatrix (Site L)) (hA : A∈spinCutAlgebra ({x}:Set _)) (z : ℝ) :
    let s := exteriorProposalRadius K g
    ‖gaussianJump (hamiltonian L b K g) A z‖≤
      Real.exp (-s*|z|+s^2)*
      ((‖(gaussianNormalization:ℂ)‖*(2*‖A‖))*(∫ t : ℝ,Real.exp (-t^2))) := by
  intro s
  let M := max |K| |g|
  have hM : 0≤M := by dsimp [M]; positivity
  have hs : 0<s := exteriorProposalRadius_pos K g
  have hsz : (10*M)*|s|≤1/2 := by
    rw [abs_of_pos hs]
    change (10*M)*(1+20*M)⁻¹≤1/2
    rw [←div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity : 0<1+20*M)).mpr (by linarith)
  have hn : (10*M)*|-s|≤1/2 := by rw [abs_neg]; exact hsz
  exact exterior_gaussianJump_tail_of_local_imaginary (hamiltonian_isHermitian L b K g) A s hs.le
    (exterior_tfim_imaginary_single_bound L b K g s x A hA hsz)
    (exterior_tfim_imaginary_single_bound L b K g (-s) x A hA hn) z

theorem exterior_integrable_exp_abs {a : ℝ} (ha : 0<a) :
    Integrable (fun z : ℝ => Real.exp (-a*|z|)) := by
  have h₁ : IntegrableOn (fun z : ℝ => Real.exp (-a*|z|)) (Iic 0) := by
    apply (integrableOn_exp_mul_Iic ha (0:ℝ)).congr_fun
    · intro z hz
      change Real.exp (a*z)=Real.exp (-a*|z|)
      rw [abs_of_nonpos hz,neg_mul_neg]
    · exact measurableSet_Iic
  have h₂ : IntegrableOn (fun z : ℝ => Real.exp (-a*|z|)) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) (0:ℝ)).congr_fun
    · intro z hz
      change Real.exp (-a*z)=Real.exp (-a*|z|)
      rw [abs_of_pos (show 0<z from hz)]
    · exact measurableSet_Ioi
  have hh := h₁.union h₂
  rwa [Iic_union_Ioi,integrableOn_univ] at hh

open scoped BigOperators in
theorem exterior_gaussianJump_mass_spectral {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (S : Matrix n n ℂ) :
    (∫ z : ℝ,gaussianJump Q S z)=(2*Real.pi*gaussianNormalization) • S := by
  let f (ω z : ℝ) : ℝ := Real.exp (-((ω-z)^2)/4)
  let C := (gaussianNormalization:ℂ)*(Real.sqrt Real.pi:ℂ)
  let E (i j : n) := bohrEntry hQ S i j
  let w (i j : n) := hQ.eigenvalues i-hQ.eigenvalues j
  let g (z : ℝ) := Real.exp (-(1/4:ℝ)*z^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
  have he (ω z : ℝ) : f ω z=g (z-ω) := by
    dsimp [f,g]
    congr 1
    ring
  have hi (ω : ℝ) : Integrable (fun z => f ω z) := by
    simp_rw [he,sub_eq_add_neg]
    exact hg.comp_add_right _
  have hmass (ω : ℝ) : (∫ z : ℝ, f ω z)=2*Real.sqrt Real.pi := by
    simp_rw [he]
    rw [integral_sub_right_eq_self g (μ:=volume) ω]
    change (∫ z : ℝ, Real.exp (-(1/4:ℝ)*z^2))=_
    rw [integral_gaussian,show Real.pi/(1/4:ℝ)=2^2*Real.pi by ring,Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
  have hj (z : ℝ) : gaussianJump Q S z=∑i,∑j,(C*(f (w i j) z:ℂ)) • E i j := by
    rw [gaussianJump_eq_bohrMultiplier hQ,bohrMultiplier_eq_sum]
  have hJ (ω : ℝ) : Integrable (fun z => C*(f ω z:ℂ)) :=
    (hi ω).ofReal.const_mul _
  have hI (i j : n) : Integrable (fun z => (C*(f (w i j) z:ℂ)) • E i j) :=
    (hJ _).smul_const _
  have hS : ∑ i,∑ j,E i j=S := by
    simpa [bohrMultiplier_eq_sum,E] using bohrMultiplier_one hQ S
  simp_rw [hj]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j))]
  simp_rw [integral_finsetSum _ (fun j _=>hI _ j),integral_smul_const,integral_const_mul,integral_complex_ofReal,hmass]
  simp_rw [←Finset.smul_sum]
  rw [hS]
  have hSq : (Real.sqrt Real.pi:ℂ)*(Real.sqrt Real.pi:ℂ)=(Real.pi:ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_nonneg
  have hC : C*((2*Real.sqrt Real.pi:ℝ):ℂ)=((2*Real.pi*gaussianNormalization:ℝ):ℂ) := by
    dsimp only [C]
    push_cast
    linear_combination (2:ℂ)*(gaussianNormalization:ℂ)*hSq
  rw [hC]
  rfl

theorem exterior_gaussian_truncation_error {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) {a T W : ℝ} (ha : 0<a) (hT : 0≤T)
    (hb : ∀ z, ‖gaussianJump Q S z‖≤T*Real.exp (-a*|z|)) :
    let c := 2 * Real.pi * gaussianNormalization
    ‖S-c⁻¹ • (∫ z in Icc (-W) W,gaussianJump Q S z)‖ ≤
      |c⁻¹| * T * Real.exp (-(a/2)*W) * (∫ z : ℝ, Real.exp (-(a/2)*|z|)) := by
  intro c
  let f := gaussianJump Q S
  have hc : 0<c := by
    dsimp [c,gaussianNormalization]
    positivity
  have hf : Integrable f := ((exterior_integrable_exp_abs ha).const_mul T).mono'
    (continuous_gaussianJump_frequency hQ S).aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hmass : (∫ z, f z)=c • S := exterior_gaussianJump_mass_spectral hQ S
  have hh : (∫ z in (Icc (-W) W)ᶜ,f z)= c • S - ∫ z in Icc (-W) W,f z := by
    rw [setIntegral_compl measurableSet_Icc hf,hmass]
  have hid : S-c⁻¹ • (∫ z in Icc (-W) W,f z)=c⁻¹ • (∫ z in (Icc (-W) W)ᶜ,f z) := by
    rw [hh,smul_sub,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
  have hw (z : ℝ) (hz : z∈(Icc (-W) W)ᶜ) : W≤|z| := by
    by_contra h
    exact hz (abs_le.mp (le_of_lt (lt_of_not_ge h)))
  have hB : Integrable (fun z : ℝ=>T*Real.exp (-(a/2)*W)*Real.exp (-(a/2)*|z|)) :=
    (exterior_integrable_exp_abs (half_pos ha)).const_mul _
  have hE : ∫ z in (Icc (-W) W)ᶜ,‖f z‖≤
      T*Real.exp (-(a/2)*W)*(∫ z : ℝ,Real.exp (-(a/2)*|z|)) := by
    rw [←integral_const_mul]
    apply (integral_mono_ae hf.integrableOn.norm hB.integrableOn ?_).trans
    · exact setIntegral_le_integral hB (ae_of_all _ fun _=>by positivity)
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc.compl] with z hz
      refine (hb z).trans ?_
      rw [mul_assoc,←Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hT
      nlinarith only [mul_le_mul_of_nonneg_left (hw z hz) ha.le]
  rw [hid,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm f).trans hE) (abs_nonneg _)).trans_eq
    (by ring)

end TFIMCKG
