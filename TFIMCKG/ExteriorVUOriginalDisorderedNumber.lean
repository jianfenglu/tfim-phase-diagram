module
public import TFIMCKG.ExteriorVUNumberComparison
public import TFIMCKG.ExteriorTiltedOriginalDisorderedNumber

/-! The original Gaussian CKG parent controls the excitation-number frame
of any V trajectory with the stated polynomial locality and the exact
Gibbs-root tracking. In particular this applies to the literal entropy
trajectory without reselecting it or replacing it with gap transport. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 1300000 in
theorem exterior_vu_original_disordered_number
    (K g C ξ CV : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ) (hCV : 0≤CV)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS) :
    ∃ M : ℝ,0≤M ∧ ∀ (L : ℕ) (b : Boundary),
      let Q u := hamiltonian L b (disorderedManuscriptK K u) (disorderedManuscriptG g u)
      let hQ u := hamiltonian_isHermitian L b (disorderedManuscriptK K u) (disorderedManuscriptG g u)
      let Ω u := gaussianVectorizeEquiv _ (gibbsSqrt (Q u) (hQ u))
      ∀ (V : ℝ→ExteriorLROp (Site L)),entropyFlowLRBothPolynomial L b V CV →
      ∀ u∈Icc (0:ℝ) 1,∀ hV : star (V u)*V u=1 ∧ V u*star (V u)=1,
      V u (Ω 0)=Ω u →
      ∀ Y : SpinCutMatrix (Site L),
        excitationTransportedNumber ((entropyFlowProductFrame L).trans (entropyFlowUnitaryIsometry (V u) hV)) Y≤
          M*gaussianParentForm (Q u) (pauliProposals L) Y := by
  obtain ⟨D,CL,α,hD,hCL,hα,hU⟩ :=
    exterior_tilted_original_disordered_number_cubic K g C ξ hK hg hC hξ hBG hDSS
  obtain ⟨F,hF,hCompare⟩ := exterior_vu_product_number_compare CL CV α hCL hCV hα
  refine ⟨F*D,mul_nonneg hF hD.le,?_⟩
  intro L b Q hQ Ω V hVloc u hu hV hVΩ Y
  obtain ⟨U,_hU₀,hUloc,hUt⟩ := hU L b
  obtain ⟨hU₁,hU₂,hUΩ,hEnergy⟩ := hUt u hu
  have hZero : Ω 0=exteriorTiltProductONB (Site L) (0:ExcConfig (Site L)) := by
    rw [exterior_tilt_weyl_zero_gibbs]
    have he : Q 0=(0:SpinCutMatrix (Site L)) := exterior_tilt_manuscript_hamiltonian_zero L b K g
    have hG {X Z : SpinCutMatrix (Site L)} (hX : X.IsHermitian) (hZ : Z.IsHermitian)
        (h : X=Z) : gibbsSqrt X hX=gibbsSqrt Z hZ := by subst Z; rfl
    change gaussianVectorizeEquiv _ (gibbsSqrt (Q 0) (hQ 0)) =
      gaussianVectorizeEquiv _ (gibbsSqrt 0 Matrix.isHermitian_zero)
    rw [hG (hQ 0) Matrix.isHermitian_zero he]
  have hSame : U u (exteriorTiltProductONB (Site L) (0:ExcConfig (Site L))) =
      V u (exteriorTiltProductONB (Site L) (0:ExcConfig (Site L))) := by
    rw [←hZero,hUΩ,hVΩ]
  have hCmp := hCompare L b U V hUloc hVloc u hu hU₁ hU₂ hV.1 hV.2 hSame
  rw [exterior_vu_product_number_excitation_frame]
  exact exterior_vu_number_to_parent (U u) (V u) F D hF hCmp hEnergy Y

end TFIMCKG
