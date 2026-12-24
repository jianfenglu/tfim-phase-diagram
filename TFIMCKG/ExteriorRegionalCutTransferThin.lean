module
public import TFIMCKG.ExteriorRegionalCutRegister
public import TFIMCKG.ExteriorRegionalSelectedCutEnergy
public import TFIMCKG.ExteriorRegionalEntropyShift

/-! Physical cut transfer at a single selected tolerance. The scalar
argument, exact normalized lift, and a literal amplified Theorem 4.1
application are kept separate so no proof repeatedly unfolds the
regional semigroups. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
universe uA
variable {a : Type uA} [Fintype a] [DecidableEq a] [Nonempty a]

private theorem selectedCut_scalar_close (F G δ η c d : ℝ)
    (hF : 0≤F) (hδ : 0≤δ) (hc : 0≤c) (hG : G≤F+δ) (hSmall : c*Real.sqrt δ≤η/2)
    (hd : d≤η/2+c*Real.sqrt G) : d≤η+c*Real.sqrt F := by
  have hRoot : Real.sqrt G≤Real.sqrt F+Real.sqrt δ := by
    apply (Real.sqrt_le_sqrt hG).trans
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [Real.sq_sqrt hF,Real.sq_sqrt hδ,
      mul_nonneg (Real.sqrt_nonneg F) (Real.sqrt_nonneg δ)]
  have hh := mul_le_mul_of_nonneg_left hRoot hc
  rw [mul_add] at hh
  linarith only [hh,hd,hSmall]

-- Elaboration is separated from the geometric wrapper. It is only the
-- original Thm 4.1, not a new premise about the cut.
set_option maxHeartbeats 120000 in
private theorem selectedCut_uncut_fourone
    (L : ℕ) (W : Finset (Site L)) (b : Boundary) (K g η : ℝ) (hη : 0<η) (hη₁ : η≤1)
    (ρ τ : FaithfulDensityMatrix (SpinConfig W×(SpinConfig (SpinOutside W)×a)))
    (hPT : exteriorPartialTrace τ.matrix=exteriorPartialTrace ρ.matrix) :
    letI : DecidableEq (SpinConfig (SpinOutside W)×a) := instDecidableEqProd
    letI : DecidableEq (SpinConfig W×(SpinConfig (SpinOutside W)×a)) := instDecidableEqProd
    let J := exteriorRegionalIdleTensor (m:=a) W
    let H := J (hamiltonian L b K g)
    let hH := physicalEmbedding_hermitian J (hamiltonian_isHermitian L b K g)
    let p := fun i : W×Fin 3=>J (exteriorTFIMRegionalProposal L W i)
    umegakiEntropy ρ (gibbsDensity H hH)-umegakiEntropy τ (gibbsDensity H hH)≤
      η+Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize W.card η)^2)*
        Real.sqrt (gaussianParentForm H p (CFC.sqrt ρ.matrix)) :=
  exterior_regional_theorem41_idle (m:=a) L W b K g ρ τ hPT hη hη₁

set_option maxHeartbeats 120000 in

/-- No projected cut gap is used: complete passive-reference Thm 4.1
on the amplified physical model, exact normalized lift, then one
explicit absolute parent-energy cutoff fee at the selected tolerance. -/
theorem exterior_regional_physical_cut_at_accuracy_thin (M : ℝ) (hM : 0≤M) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧ ∀ (K g : ℝ),max |K| |g|≤M →
      ∀ (L : ℕ) (b : Boundary) (x : Site L) (R r : ℕ),0<r →
      ∀ (D : Finset (Site L)),
      let W := spinLightConeBall b x R
      ∀(hW : W⊆D),spinLightConeBall b x (R+1)⊆D →
      (∀ y∈W,spinLightConeBall b y (r+1)⊆D) →
      ∀ {a : Type uA} [Fintype a] [DecidableEq a] [Nonempty a],
      ∀ (ρ τ : FaithfulDensityMatrix (SpinConfig D×a)),compressedMomentsMatch D W ρ τ →
      ∀ (η : ℝ),0<η → η<1/2 →
      let K₀ := Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize W.card (η/2))^2)
      K₀*Real.sqrt ((W.card:ℝ)*C*Real.exp (-c*(r:ℝ)))≤η/2 →
      let Q := physicalIdleEmbedding (m:=a) (regionalCompressedHamiltonian b K g D)
      let hQ := physicalEmbedding_hermitian (physicalIdleEmbedding (m:=a))
        (regionalCompressedHamiltonian_hermitian b K g D)
      let p (i : W×Fin 3) := physicalIdleEmbedding (m:=a)
        (regionalCompressedPauli D i.1.1 (hW i.1.2) i.2)
      umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ) ≤
        η+K₀*Real.sqrt (gaussianParentForm Q p (CFC.sqrt ρ.matrix)) := by
  obtain ⟨C,c,hC,hc,hCut⟩ := exterior_regional_uniform_augmented_cut_energy.{uA} M hM
  refine ⟨C,c,hC,hc,?_⟩
  intro K g hKg L b x R r hr D W hW hPad₀ hPad a _ _ _ ρ τ hMom η hη hη₁ K₀ hSmall Q hQ p
  letI : DecidableEq (SpinConfig (SpinOutside W)×a) := instDecidableEqProd
  letI : DecidableEq (SpinConfig W×(SpinConfig (SpinOutside W)×a)) := instDecidableEqProd
  let J := exteriorRegionalIdleTensor (m:=a) W
  let E := exteriorRegCutEmbed (a:=a) D W
  let ρ' := exteriorRegNormalizedLift E ρ
  let τ' := exteriorRegNormalizedLift E τ
  let H := J (hamiltonian L b K g)
  let Hc := J (spinInteriorHamiltonian (bonds L b) D K g)
  let q := fun i : W×Fin 3=>J (exteriorTFIMRegionalProposal L W i)
  have hJ : Function.Injective J := exterior_regional_idle_tensor_injective W
  have hE : Function.Injective E := exterior_reg_cut_embed_injective D W
  have hH : H.IsHermitian := physicalEmbedding_hermitian J (hamiltonian_isHermitian L b K g)
  have hHc : Hc.IsHermitian := physicalEmbedding_hermitian J
    (isHermitian_spinInteriorHamiltonian (bonds L b) D K g)
  have hQeq : E Q=Hc := by
    change E (physicalIdleEmbedding (m:=a) (regionalCompressedHamiltonian b K g D))=_
    rw [exterior_reg_cut_embed_idle,regionalCompressedHamiltonian_embed]
  have hpEq : (fun i=>E (p i))=q := by
    funext i
    unfold p q exteriorTFIMRegionalProposal
    rw [exterior_reg_cut_embed_idle,regionalCompressedPauli_embed]
  have hPT : exteriorPartialTrace τ'.matrix=exteriorPartialTrace ρ'.matrix :=
    exterior_reg_normalized_lift_moments D W E (exterior_reg_cut_embed_supported D W) ρ τ hMom
  have hMC : compressedMomentsMatch W W ρ' τ' := (exterior_compressed_moments_iff W _ _).mpr hPT
  have hOff : compressedExterior W W (H-Hc) := by
    intro A hA
    change Commute (J (hamiltonian L b K g)-J (spinInteriorHamiltonian (bonds L b) D K g))
      (physicalIdleEmbedding A)
    rw [←map_sub,←exterior_regional_idle_tensor_inside]
    have h := spinCut_difference_commutes_ball b K g x R D hPad₀ (spinEmbedInterior W A)
      (spinEmbedInterior_mem W A)
    have hc : Commute (hamiltonian L b K g-spinInteriorHamiltonian (bonds L b) D K g)
        (spinEmbedInterior W A) := by simpa only [neg_sub] using h.neg_left
    exact hc.map J
  have h₄ := selectedCut_uncut_fourone L W b K g (η/2)
    (by positivity) (by linarith only [hη₁]) ρ' τ' hPT
  change umegakiEntropy ρ' (gibbsDensity H hH)-umegakiEntropy τ' (gibbsDensity H hH) ≤
    η/2+K₀*Real.sqrt (gaussianParentForm H q (CFC.sqrt ρ'.matrix)) at h₄
  have hDiff := exterior_reg_cut_entropy_difference_eq_of_sub W ρ' τ' hMC hH hHc hOff
  let F := gaussianParentForm Q p (CFC.sqrt ρ.matrix)
  let Δ := (W.card:ℝ)*C*Real.exp (-c*(r:ℝ))
  have hF : 0≤F := gaussianParentForm_nonneg ..
  have hΔ : 0≤Δ := by unfold Δ; positivity
  have hRR : gaussianParentForm Hc q (CFC.sqrt ρ'.matrix)=F := by
    rw [←hQeq,←hpEq]
    exact exterior_reg_lift_parent_exact E hE hQ p ρ
  have hEnergy : gaussianParentForm H q (CFC.sqrt ρ'.matrix)≤F+Δ := by
    rw [←hRR]
    exact hCut K g hKg L b W D r hr hPad J hJ ρ'
  have hEqG (A B : Matrix (SpinConfig W×(SpinConfig (SpinOutside W)×a))
      (SpinConfig W×(SpinConfig (SpinOutside W)×a)) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (he : A=B) :
      gibbsDensity A hA=gibbsDensity B hB := by subst B; rfl
  have hgQ : exteriorRegNormalizedLift E (gibbsDensity Q hQ)=gibbsDensity Hc hHc :=
    (exterior_reg_lift_gibbs_normalized E hQ).trans
      (hEqG _ _ (physicalEmbedding_hermitian E hQ) hHc hQeq)
  have hEρ := exterior_reg_lift_relative_entropy E ρ (gibbsDensity Q hQ)
  have hEτ := exterior_reg_lift_relative_entropy E τ (gibbsDensity Q hQ)
  rw [hgQ] at hEρ hEτ
  change umegakiEntropy ρ' (gibbsDensity Hc hHc)=_ at hEρ
  change umegakiEntropy τ' (gibbsDensity Hc hHc)=_ at hEτ
  rw [←hEρ,←hEτ,←hDiff]
  exact selectedCut_scalar_close F _ Δ η K₀ _ hF hΔ (Real.exp_nonneg _)
    hEnergy hSmall h₄

end TFIMCKG
