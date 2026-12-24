module
public import TFIMCKG.EntropyFlowRotationLocality
public import TFIMCKG.EntropyFlowPhysicalVectors
public import TFIMCKG.ExteriorUniformCollarClock
public import TFIMCKG.ExteriorDoubledCutSupport

/-! The primitive term of the actual entropy generator has a uniform,
strictly supported, doubled-space TFIM-ball approximant. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator Interval

theorem entropyFlowRotation_mem_spinAlg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set ι) {Q A : SpinCutMatrix ι} (hQ : Q.IsHermitian)
    (hQS : Q∈spinCutAlgebra S) (hA : A∈spinCutAlgebra S) :
    entropyFlowRotation hQ A∈spinCutAlgebra S := by
  let V := (spinCutAlgebra S).toSubmodule.restrictScalars ℝ
  have hprim (t : ℝ) : entropyFlowRotationOrbitPrimitive Q A t ∈ V := by
    let f (u : ℝ) : V := ⟨heisenbergTime Q A u-heisenbergTime Q A (-u),
      V.sub_mem (heisenbergTime_mem_spinCutAlgebra S hQS hA u)
        (heisenbergTime_mem_spinCutAlgebra S hQS hA (-u))⟩
    change (∫ u in (0:ℝ)..t, _)∈V
    rw [show (∫ u in (0:ℝ)..t, heisenbergTime Q A u-heisenbergTime Q A (-u)) =
        V.subtypeₗᵢ (∫ u in (0:ℝ)..t, f u) from V.subtypeₗᵢ.intervalIntegral_comp_comm f]
    exact (∫ u in (0:ℝ)..t, f u).property
  let F (t : ℝ) : V := ⟨entropyFlowRotationWeight t • entropyFlowRotationOrbitPrimitive Q A t,
    V.smul_mem _ (hprim t)⟩
  have hF : (∫ t : ℝ, entropyFlowRotationWeight t • entropyFlowRotationOrbitPrimitive Q A t) ∈
      spinCutAlgebra S := by
    rw [show (∫ t : ℝ, entropyFlowRotationWeight t • entropyFlowRotationOrbitPrimitive Q A t) =
        V.subtypeₗᵢ (∫ t : ℝ, F t) from V.subtypeₗᵢ.integral_comp_comm F]
    exact (∫ t : ℝ, F t).property
  rw [entropyFlowRotation_eq_realTimePrimitive hQ A]
  exact (spinCutAlgebra S).smul_mem hF _

section Doubled
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def entropyFlowEuclideanRotation (W : Matrix n n ℂ) :
    EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n) :=
  exteriorMultiplier true W-exteriorMultiplier false W

theorem entropyFlowEuclideanRotation_apply (W Y : Matrix n n ℂ) :
    entropyFlowEuclideanRotation W (gaussianVectorizeEquiv n Y) =
      gaussianVectorizeEquiv n (W*Y-Y*W) := by
  unfold entropyFlowEuclideanRotation
  rw [sub_apply,exteriorMultiplier_apply,exteriorMultiplier_apply,←map_sub]
  rfl

private theorem entropyFlow_rotationMultiplier_sub (l : Bool) (A B : Matrix n n ℂ) :
    exteriorMultiplier l (A-B)=exteriorMultiplier l A-exteriorMultiplier l B := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv _).surjective v
  rw [sub_apply,exteriorMultiplier_apply,exteriorMultiplier_apply,
    exteriorMultiplier_apply,←map_sub]
  cases l <;> simp [Matrix.mul_sub,Matrix.sub_mul]

theorem entropyFlowEuclideanRotation_sub_norm (A B : Matrix n n ℂ) :
    ‖entropyFlowEuclideanRotation A-entropyFlowEuclideanRotation B‖ ≤ 2*‖A-B‖ := by
  have h : entropyFlowEuclideanRotation A-entropyFlowEuclideanRotation B =
      entropyFlowEuclideanRotation (A-B) := by
    simp only [entropyFlowEuclideanRotation,entropyFlow_rotationMultiplier_sub]
    abel
  rw [h,entropyFlowEuclideanRotation]
  exact (norm_sub_le _ _).trans ((add_le_add (exterior_multiplier_norm_le true (A-B))
    (exterior_multiplier_norm_le false (A-B))).trans_eq (by ring))
end Doubled

theorem entropyFlowEuclideanRotation_supported {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set ι} {W : SpinCutMatrix ι} (hW : W∈spinCutAlgebra S) :
    exteriorDoubledLocalCLM S (entropyFlowEuclideanRotation W) :=
  exterior_doubled_local_clm_sub (exterior_multiplier_exact_paired_support hW true)
    (exterior_multiplier_exact_paired_support hW false)

/-- Uniform along any interaction path in the fixed coupling envelope;
same center, ball, and clock scale as the previously checked physical flow.
This applies to `V`'s rotation term, not to the different `U` generator. -/
theorem entropyFlowEuclideanRotation_tfim_uniform_cut (M : ℝ) (hM : 0≤M)
    (K g : ℝ) (hKg : max |K| |g|≤M)
    (L : ℕ) (b : Boundary) (x : Site L) (r ℓ : ℕ) (hrℓ : r≤ℓ)
    (X : SpinCutMatrix (Site L)) (hX : X∈spinCutAlgebra (spinLightConeBall b x r:Set _)) :
    let ν := 1+20*M*Real.exp 1
    let θ := Real.pi/(Real.pi+ν)
    let Q := hamiltonian L b K g
    let hQ : Q.IsHermitian := hamiltonian_isHermitian L b K g
    let S := spinLightConeBall b x ℓ
    let Rc := spinInteriorHamiltonian (bonds L b) S K g
    let hR : Rc.IsHermitian := isHermitian_spinInteriorHamiltonian (bonds L b) S K g
    let A := entropyFlowEuclideanRotation (entropyFlowRotation hQ X)
    let B := entropyFlowEuclideanRotation (entropyFlowRotation hR X)
    exteriorDoubledLocalCLM (S:Set _) B ∧ ‖A-B‖ ≤
      2*((2+10*((spinLightConeBall b x r).card:ℝ)*M)*‖X‖*
        Real.exp (-θ*((ℓ:ℝ)-1-(r:ℝ)))*entropyFlowRotationMoment (θ*ν)) := by
  intro ν θ Q hQ S Rc hR A B
  have hν : 0≤ν := by unfold ν; positivity
  have hden := add_pos_of_pos_of_nonneg Real.pi_pos hν
  have hθ : 0≤θ := (div_pos Real.pi_pos hden).le
  have hle : θ≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hv : θ*ν<4*Real.pi := by
    change Real.pi/(Real.pi+ν)*ν<_
    rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
    nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le hν]
  let W := spinLightConeBall b x r
  have hXS : X∈spinCutAlgebra (S:Set _) :=
    exterior_spinCut_mono (fun y hy =>
      (mem_spinLightConeBall_iff_dist b x y ℓ).mpr
        (((mem_spinLightConeBall_iff_dist b x y r).mp hy).trans_le hrℓ)) hX
  refine ⟨entropyFlowEuclideanRotation_supported (entropyFlowRotation_mem_spinAlg _ hR
    (spinInterior_mem _ _ _ _) hXS), ?_⟩
  have hi := entropyFlowRotation_cut_of_capped_history hQ hR
    X X (x:=(ℓ:ℝ)-1-(r:ℝ)) (b:=(2+10*(W.card:ℝ)*M)*‖X‖)
    (by positivity) hν hθ hle hv
  apply (entropyFlowEuclideanRotation_sub_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply hi
  intro u
  apply (tfim_region_realTimeCut_ball L b K g x r ℓ hrℓ W (by rfl) X hX u).trans
  apply exterior_increase_history_bound (by positivity)
  · gcongr
  · unfold ν
    gcongr

end TFIMCKG
