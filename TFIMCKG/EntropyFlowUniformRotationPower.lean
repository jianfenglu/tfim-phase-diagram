module
public import TFIMCKG.EntropyFlowUniformResidualSummand
public import TFIMCKG.EntropyFlowPolynomialLRKernel
public import TFIMCKG.TransportStretchedTail
public import TFIMCKG.EntropyFlowExactTrajectory

/-! Per-anchor source rotation at the same power-16 as the actual residual
generator, including the small cutoff radii. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

theorem entropyFlowEuclideanRotation_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    entropyFlowEuclideanRotation (0:Matrix n n ℂ)=0 := by
  ext1 z
  obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv n).surjective z
  rw [entropyFlowEuclideanRotation_apply]
  simp

theorem entropyFlowEuclideanRotation_norm_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (W : Matrix n n ℂ) : ‖entropyFlowEuclideanRotation W‖≤2*‖W‖ := by
  simpa only [entropyFlowEuclideanRotation_zero,sub_zero] using
    entropyFlowEuclideanRotation_sub_norm W 0

set_option maxHeartbeats 400000 in
theorem entropyFlow_uniform_rotation_power16 (M P : ℝ) (hM : 0≤M) (hP : 0≤P) (r₀ : ℕ) (hr₀ : 0<r₀) :
    ∃ C : ℝ,0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M →
      ∀ (L : ℕ) (b : Boundary) (x : Site L) (X : SpinCutMatrix (Site L)),
    ‖X‖≤P → X∈spinCutAlgebra (spinLightConeBall b x r₀:Set _) →
    ∀ ℓ : ℕ, ∃ U : EntropyFlowSpinOp L, exteriorDoubledLocalCLM (spinLightConeBall b x ℓ:Set _) U ∧
      (ℓ=0 → U=0) ∧ ‖entropyFlowEuclideanRotation (entropyFlowRotation (hamiltonian_isHermitian L b K g) X)-U‖≤
        C*entropyFlowLRWeight 16 (ℓ:ℝ) := by
  let ν := 1+20*M*Real.exp 1
  let θ := Real.pi/(Real.pi+ν)
  have hθ : 0<θ := by unfold θ ν; positivity
  let m := entropyFlowRotationMoment (θ*ν)
  have hm : 0≤m := entropyFlowRotationMoment_nonneg _
  let C₀ := 2*((2+10*(2*(r₀:ℝ)+1)^2*M)*P)*Real.exp (θ*(1+(r₀:ℝ)))*m
  have hC₀ : 0≤C₀ := by unfold C₀; positivity
  obtain ⟨F,hF,hFx⟩ := transport_stretched_to_power θ 1 hθ (by norm_num) 16
  let C₁ := (2*P*entropyFlowRotationMoment 0)*(1+(r₀:ℝ))^16
  have h₀ : 0≤entropyFlowRotationMoment 0 := entropyFlowRotationMoment_nonneg _
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  refine ⟨C₀*F+C₁,by positivity,?_⟩
  intro K g hKg L b x X hXn hXS ℓ
  let A := entropyFlowEuclideanRotation (entropyFlowRotation (hamiltonian_isHermitian L b K g) X)
  let S := spinLightConeBall b x ℓ
  have hw : 0≤entropyFlowLRWeight 16 (ℓ:ℝ) := entropyFlowLRWeight_nonneg _ _ (Nat.cast_nonneg _)
  by_cases hℓ : r₀≤ℓ
  · let W := spinLightConeBall b x r₀
    let R := spinInteriorHamiltonian (bonds L b) S K g
    let hR : R.IsHermitian := isHermitian_spinInteriorHamiltonian (bonds L b) S K g
    let U : EntropyFlowSpinOp L := entropyFlowEuclideanRotation (entropyFlowRotation hR X)
    have hh : exteriorDoubledLocalCLM (S:Set (Site L)) U ∧ ‖A-U‖≤
        2*((2+10*(W.card:ℝ)*M)*‖X‖*Real.exp (-θ*((ℓ:ℝ)-1-(r₀:ℝ)))*m) :=
      entropyFlowEuclideanRotation_tfim_uniform_cut M hM K g hKg L b x r₀ ℓ hℓ X hXS
    have hCard : (W.card:ℝ)≤(2*(r₀:ℝ)+1)^2 := by exact_mod_cast card_spinLightConeBall_le_square b x r₀
    have hExp : Real.exp (-θ*((ℓ:ℝ)-1-(r₀:ℝ)))=
        Real.exp (θ*(1+(r₀:ℝ)))*Real.exp (-θ*(ℓ:ℝ)) := by rw [←Real.exp_add]; congr 1; ring
    have hComp : 2+10*(W.card:ℝ)*M≤2+10*(2*(r₀:ℝ)+1)^2*M :=
      add_le_add (le_refl (2:ℝ)) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCard (show (0:ℝ)≤10 by norm_num)) hM)
    have hBase : 0≤2+10*(2*(r₀:ℝ)+1)^2*M := by positivity
    refine ⟨U,hh.1,(fun hz=>False.elim (by omega)),hh.2.trans ?_⟩
    rw [hExp]
    have he' : 2*((2+10*(W.card:ℝ)*M)*‖X‖*(Real.exp (θ*(1+(r₀:ℝ)))*Real.exp (-θ*(ℓ:ℝ)))*m)≤
        C₀*Real.exp (-θ*(ℓ:ℝ)) := by
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul hComp hXn (norm_nonneg X) hBase) (by positivity)) hm)
        (show (0:ℝ)≤2 by norm_num)).trans_eq
      unfold C₀
      ring
    have hf := hFx ℓ
    rw [Real.rpow_one] at hf
    exact he'.trans (((mul_le_mul_of_nonneg_left hf hC₀).trans_eq
      (by unfold entropyFlowLRWeight; ring)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) hw))
  · have hh := (entropyFlowEuclideanRotation_norm_le (entropyFlowRotation
        (hamiltonian_isHermitian L b K g) X)).trans
        (mul_le_mul_of_nonneg_left (entropyFlowRotation_norm_le (hamiltonian_isHermitian L b K g) X)
          (by norm_num : 0≤(2:ℝ)))
    have hn : ‖A‖≤2*P*entropyFlowRotationMoment 0 := hh.trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXn h₀)
        (show (0:ℝ)≤2 by norm_num)).trans_eq (by ring))
    have hle : (ℓ:ℝ)≤(r₀:ℝ) := by exact_mod_cast (Nat.le_of_not_ge hℓ)
    have hSmall : 2*P*entropyFlowRotationMoment 0≤C₁*entropyFlowLRWeight 16 (ℓ:ℝ) := by
      unfold C₁ entropyFlowLRWeight
      rw [mul_one_div]
      apply (le_div_iff₀ (by positivity)).mpr
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 16)
        (by positivity)
    have hZero : exteriorDoubledLocalCLM (S:Set (Site L)) (0:EntropyFlowSpinOp L) := by
      refine ⟨(0:Module.End ℂ (SpinCutMatrix (Site L))),(spinDoubledAlgebra (S:Set (Site L))).zero_mem,?_⟩
      intro Y
      simp only [zero_apply,LinearMap.zero_apply,map_zero]
    refine ⟨(0:EntropyFlowSpinOp L),hZero,fun _=>rfl,?_⟩
    change ‖A-(0:EntropyFlowSpinOp L)‖≤_
    rw [sub_zero]
    exact hn.trans (hSmall.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg hC₀ hF)) hw))

end TFIMCKG
