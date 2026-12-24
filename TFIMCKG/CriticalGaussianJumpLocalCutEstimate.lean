module
public import TFIMCKG.CriticalDarkGaussianGradient
public import TFIMCKG.TFIMGaussianLocality

/-! Exponential filtered endpoint cut bounds in the **operator norm
of the actual doubled jumps**, before taking their quadratic form. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

section General
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem criticalGaussianVectorize_norm_eq_cutHS (Y : Matrix n n ℂ) :
    ‖gaussianVectorizeEquiv n Y‖ = cutHSNorm Y := by
  have h : ‖gaussianVectorizeEquiv n Y‖^2 = cutHSNorm Y^2 :=
    (gaussianVectorize_norm_sq Y).trans (cutHSNorm_sq Y).symm
  apply le_antisymm
  · exact (sq_le_sq₀ (norm_nonneg _) (cutHSNorm_nonneg _)).mp h.le
  · exact (sq_le_sq₀ (cutHSNorm_nonneg _) (norm_nonneg _)).mp h.ge

theorem criticalGaussianParentJumpCLM_norm_le {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) {B : ℝ} (hBn : 0≤B)
    (hB : ∀ v z, ‖heisenbergTime Q (gaussianJump Q S z) v‖ ≤ B) (v z : ℝ) :
    ‖criticalGaussianParentJumpCLM Q S v z‖ ≤ B*(1+Real.exp (z/2+1/4)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBn (by positivity))
  intro x
  obtain ⟨Y, rfl⟩ := (gaussianVectorizeEquiv n).surjective x
  rw [criticalGaussianParentJumpCLM_vec,criticalGaussianVectorize_norm_eq_cutHS,
    criticalGaussianVectorize_norm_eq_cutHS]
  exact cutHSNorm_gradient_bound hQ S Y hB v z

private theorem criticalDarkRealTime_smul (Q X : Matrix n n ℂ) (v c : ℝ) :
    heisenbergTime Q (c • X) v = c • heisenbergTime Q X v := by
  simp only [heisenbergTime, Matrix.mul_smul, Matrix.smul_mul]

theorem criticalGaussianParentJumpCLM_sub_norm_le
    {Q K : Matrix n n ℂ} (hQ : Q.IsHermitian) (hK : K.IsHermitian) (S : Matrix n n ℂ)
    (v z d : ℝ) (hd : 0≤d)
    (hδ : ∀ a, ‖heisenbergTime Q (gaussianJump Q S a) v -
      heisenbergTime K (gaussianJump K S a) v‖ ≤ d) :
    ‖criticalGaussianParentJumpCLM Q S v z - criticalGaussianParentJumpCLM K S v z‖ ≤
      d*(1+Real.exp (z/2+1/4)) := by
  let L (H : Matrix n n ℂ) (a : ℝ) := heisenbergTime H (gaussianJump H S a) v
  let R (H : Matrix n n ℂ) := heisenbergTime H (gaussianRightEndpoint H S z) v
  let c := Real.exp (z/2+1/4)
  have hc : 0≤c := (Real.exp_pos _).le
  have hs {H : Matrix n n ℂ} (hH : H.IsHermitian) : R H = c • L H (z+1) := by
    dsimp [R,c,L]
    rw [gaussianRightEndpoint_eq_shift hH,criticalDarkRealTime_smul]
  have hRight : ‖R Q - R K‖ ≤ c*d := by
    rw [hs hQ,hs hK,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hδ (z+1)) hc
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hd (by positivity))
  intro x
  obtain ⟨Y, rfl⟩ := (gaussianVectorizeEquiv n).surjective x
  rw [ContinuousLinearMap.sub_apply, criticalGaussianParentJumpCLM_vec,
    criticalGaussianParentJumpCLM_vec, ←map_sub,
    criticalGaussianVectorize_norm_eq_cutHS, criticalGaussianVectorize_norm_eq_cutHS]
  change cutHSNorm ((L Q z*Y-Y*R Q)-(L K z*Y-Y*R K)) ≤ d*(1+c)*cutHSNorm Y
  rw [show (L Q z*Y-Y*R Q)-(L K z*Y-Y*R K) =
    (L Q z-L K z)*Y-Y*(R Q-R K) by simp only [sub_mul,mul_sub]; abel_nf]
  calc
    _ ≤ cutHSNorm ((L Q z-L K z)*Y) + cutHSNorm (Y*(R Q-R K)) := cutHSNorm_sub_le _ _
    _ ≤ d*cutHSNorm Y+(c*d)*cutHSNorm Y :=
      add_le_add ((cutHSNorm_mul_left _ _).trans
        (mul_le_mul_of_nonneg_right (hδ z) (cutHSNorm_nonneg _)))
        ((cutHSNorm_mul_right _ _).trans
          (mul_le_mul_of_nonneg_right hRight (cutHSNorm_nonneg _)))
    _ = _ := by ring
end General

def tfimCriticalDarkCutJump (L : ℕ) (b : Boundary) (K g : ℝ)
    (i : Site L) (r : ℕ) (a : Fin 3) (v z : ℝ) : TFIMCellOp L :=
  criticalGaussianParentJumpCLM
    (spinInteriorHamiltonian (bonds L b) (spinLightConeBall b i r) K g)
    (pauliProposals L (i,a)) v z

theorem tfimCriticalDarkJump_cut_pointwise (K g : ℝ) :
    ∃ B C ν : ℝ, 0≤B ∧ 0≤C ∧ 0≤ν ∧
      ∀ (L : ℕ) (b : Boundary) (i : Site L) (r : ℕ), 0<r → ∀ (a : Fin 3) (v z : ℝ),
      ‖tfimCriticalDarkJump L b K g i a v z‖≤B*(1+Real.exp (z/2+1/4)) ∧
      ‖tfimCriticalDarkCutJump L b K g i r a v z‖≤B*(1+Real.exp (z/2+1/4)) ∧
      ‖tfimCriticalDarkJump L b K g i a v z-tfimCriticalDarkCutJump L b K g i r a v z‖≤
        C*(1+Real.exp (z/2+1/4))*min 1 (Real.exp (-((r:ℝ)-1)+ν*|v|)) := by
  let M := max |K| |g|
  let D := 2+10*M
  let ν := 1+20*M*Real.exp 1
  let B := ‖(gaussianNormalization:ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2)
  let C := ‖(gaussianNormalization:ℂ)‖*D *
    ∫ t : ℝ, Real.exp (-t^2)*Real.exp (ν*|t|)
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left _ _)
  have hD : 0≤D := by dsimp [D]; positivity
  have hv : 0≤ν := by dsimp [ν]; positivity
  have hI : 0≤∫ t : ℝ, Real.exp (-t^2) := integral_nonneg fun _=>(Real.exp_pos _).le
  have hB : 0≤B := mul_nonneg (norm_nonneg _) hI
  have hC : 0≤C := mul_nonneg (mul_nonneg (norm_nonneg _) hD)
    (integral_nonneg fun _=>mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  refine ⟨B,C,ν,hB,hC,hv,?_⟩
  intro L b i r hr a v z
  let Q := hamiltonian L b K g
  let R := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b i r) K g
  let S := pauliProposals L (i,a)
  have hQ : Q.IsHermitian := hamiltonian_isHermitian L b K g
  have hR : R.IsHermitian :=
    isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b i r) K g
  obtain ⟨_,_,h1,h2,hδ⟩ := gaussianFiltered_cut_bounds hQ hR S hD hv
    (tfim_pauli_realTimeCut_ball L b K g i r hr a)
  have hu : (‖(gaussianNormalization:ℂ)‖*‖S‖)*(∫ t : ℝ, Real.exp (-t^2))≤B := by
    change (‖(gaussianNormalization:ℂ)‖*‖S‖)*(∫ t : ℝ, Real.exp (-t^2))≤_
    exact mul_le_mul_of_nonneg_right (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (norm_pauliProposals_spectral_le L i a) (norm_nonneg _)) hI
  change ‖criticalGaussianParentJumpCLM Q S v z‖≤_ ∧
    ‖criticalGaussianParentJumpCLM R S v z‖≤_ ∧
    ‖criticalGaussianParentJumpCLM Q S v z-criticalGaussianParentJumpCLM R S v z‖≤_
  refine ⟨criticalGaussianParentJumpCLM_norm_le hQ S hB (fun v z=>(h1 v z).trans hu) v z,
    criticalGaussianParentJumpCLM_norm_le hR S hB (fun v z=>(h2 v z).trans hu) v z, ?_⟩
  let d := C*min 1 (Real.exp (-((r:ℝ)-1)+ν*|v|))
  have hd : 0≤d := mul_nonneg hC (le_min zero_le_one (Real.exp_pos _).le)
  have h := criticalGaussianParentJumpCLM_sub_norm_le hQ hR S v z d hd (hδ v)
  exact h.trans_eq (by dsimp [d]; ring)

end TFIMCKG
