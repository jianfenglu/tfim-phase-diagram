module
public import TFIMCKG.ExteriorRegionalOriginalRelaxation
public import TFIMCKG.ExteriorRegionalFixedSupportCB

/-! Extend the original scalar estimate from real Hermitian unit tests
to all observables, then amplify only the bounded physical support. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Complex
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exterior_regional_clm_norm_from_hermitian_unit
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F : Matrix n n ℂ→L[ℂ]V) {ε : ℝ} (hε : 0≤ε)
    (h : ∀ X : Matrix n n ℂ,X.IsHermitian→‖X‖=1→‖F X‖≤ε) :
    ‖F‖≤2*ε := by
  have hh (X : Matrix n n ℂ) (hX : X.IsHermitian) : ‖F X‖≤ε*‖X‖ := by
    by_cases h₀ : X=0
    · simp [h₀]
    · have hXp : 0<‖X‖ := norm_pos_iff.mpr h₀
      let a := ‖X‖⁻¹
      have ha : 0<a := inv_pos.mpr hXp
      let Y := (a:ℂ) • X
      have hY : Y.IsHermitian := hX.smul (by simp [IsSelfAdjoint])
      have hy : ‖Y‖=1 := by
        unfold Y
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.le,inv_mul_cancel₀ hXp.ne']
      have hb := h Y hY hy
      unfold Y at hb
      rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.le] at hb
      unfold a at hb
      rwa [←div_eq_inv_mul,div_le_iff₀ hXp] at hb
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  let A := (realPart X : Matrix n n ℂ)
  let B := (imaginaryPart X : Matrix n n ℂ)
  have h₁ : ‖F A‖≤ε*‖X‖ := (hh A (realPart X).property).trans (mul_le_mul_of_nonneg_left (realPart.norm_le X) hε)
  have h₂ : ‖F B‖≤ε*‖X‖ := (hh B (imaginaryPart X).property).trans (mul_le_mul_of_nonneg_left (imaginaryPart.norm_le X) hε)
  rw [←show A+Complex.I • B=X from realPart_add_I_smul_imaginaryPart X,map_add,map_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Complex.norm_I,one_mul]
  exact (add_le_add h₁ h₂).trans_eq (by rw [realPart_add_I_smul_imaginaryPart];ring)

universe uIdle

theorem exterior_regional_original_relaxation_cb
    (M k clock F α : ℝ) (hM : 0≤M) (hk : 0≤k) (hclock : 200*k+20≤clock) (hF : 0≤F) (hα : 0<α)
    (R₀ : ℕ) (hR₀ : 0<R₀) :
    ∃ c C : ℝ,0<c ∧ 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M → exteriorVarFinalConstant K g≤k →
    ∀ (L : ℕ) (b : Boundary) (x y : Site L) (R : ℕ),2*R₀≤R →
      y∈spinLightConeBall b x (R/2) →
    ∀ (Y : Finset (Site L)),Y⊆spinLightConeBall b y R₀ →
    (∀ X : SpinCutMatrix Y,X.IsHermitian→‖X‖=1→∀ j : ℕ,
      let W := spinLightConeBall b y (exteriorDyadicRadius R₀ j)
      let E := exteriorRegisterReindex (spinRegisterSplit W)
      let Q := hamiltonian L b K g
      exteriorTiltTestEnvelope (E Q) (physicalEmbedding_hermitian E.toStarAlgHom (hamiltonian_isHermitian L b K g))
        (E (spinInteriorStarEmbedding Y X)) (F*Real.exp (-α*(exteriorDyadicRadius R₀ j:ℝ)))) →
    ∀ t : ℝ,Real.exp (clock*(1+(R:ℝ))^4)≤t →
    ∀{a : Type uIdle} [Fintype a] [DecidableEq a] [Nonempty a],
    let hQ := hamiltonian_isHermitian L b K g
    let B := spinLightConeBall b x R
    let p := exteriorTFIMRegionalProposal L B
    let G := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
    let σ := gibbsDensity (hamiltonian L b K g) hQ
    ‖exteriorRegionalRectAmplify (a:=a)
      (exteriorRegionalCenteredOnSupport Y σ.matrix (NormedSpace.exp (t • G)))‖≤C*Real.exp (-c*(R:ℝ)) := by
  obtain ⟨c,C,hc,hC,h⟩ := exterior_regional_original_relaxation_scalar M k clock F α hM hk hclock hF hα
  let A := 2*((2:ℝ)^((2*R₀+1)^2))^2
  refine ⟨c,A*C,hc,by unfold A;positivity,?_⟩
  intro K g hKg hVar L b x y R hR hy Y hY hLPPL t ht a _ _ _ hQ B p G σ
  let E := spinInteriorStarEmbedding Y
  let T := exteriorRegionalCenteredOnSupport Y σ.matrix (NormedSpace.exp (t • G))
  have hScalar (X : SpinCutMatrix Y) (hX : X.IsHermitian) (hXn : ‖X‖=1) : ‖T X‖≤C*Real.exp (-c*(R:ℝ)) := by
    have he : ‖E X‖=1 := (NonUnitalStarAlgHom.norm_map E (spinInteriorStarEmbedding_injective Y) X).trans hXn
    unfold T
    rw [exterior_regional_centered_on_support_apply]
    exact h K g hKg hVar L b x y R₀ R hR₀ hR hy (E X) (physicalEmbedding_hermitian E hX) he
      (hLPPL X hX hXn) t ht
  have hn := exterior_regional_clm_norm_from_hermitian_unit T (by positivity) hScalar
  apply (exterior_regional_rect_amplification_le T).trans
  calc _ ≤ ((2:ℝ)^((2*R₀+1)^2))^2*(2*(C*Real.exp (-c*(R:ℝ)))) :=
        mul_le_mul (exterior_regional_fixed_support_card Y hY) hn (norm_nonneg _) (by positivity)
       _ = _ := by unfold A;ring

end TFIMCKG
