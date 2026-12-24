module
public import TFIMCKG.ExteriorTiltedCubicActiveClock
public import TFIMCKG.ExteriorTiltedCentralClockBudget

/-! The actual far-source branch of Prop.6.4: (6.6) and (6.7) now use
one literal deleted field, one true physical cutoff, and the same
Hamiltonian and normalized vectors as the slab recurrence. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator

def exteriorTiltActualCentralError {L : ℕ} (b : Boundary) (i : Site L)
    (K g : ℝ) (r c : ℕ) (O₀ : SpinCutMatrix (Site L×Bool)) : ℝ :=
  (2+10*((spinLightConeBall b i r).card:ℝ)*max |K| |g|)*‖O₀‖*
    Real.exp (-(exteriorFarVelocityFraction K g)*((c-1-r:ℕ):ℝ))

def exteriorTiltActualCentralScreen {L : ℕ} (b : Boundary) (i : Site L)
    (K g d : ℝ) (r c : ℕ) (O₀ : SpinCutMatrix (Site L×Bool)) : ℝ :=
  d+(2*sechExpMoment (exteriorFarVelocityFraction K g*exteriorFarVelocity K g))^2*
    exteriorTiltActualCentralError b i K g r c O₀

set_option maxHeartbeats 2600000 in
theorem exterior_tilted_cubic_slab_far_active (M : ℝ) (hM : 0≤M) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧
    ∀ (L : ℕ) (b : Boundary) (K g : ℝ),0≤K → 0≤g →
      ∀ (i x : Site L) (R ρ ℓ r₀ : ℕ),
        80≤R → R≤2*ρ → 16*(ℓ+1)≤R → 0<r₀ → 2*(r₀+1)≤ℓ →
      ∀ (j : CutTermLabel L b), x∈cutTermSupport j →
        j∈exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ) →
      ∀ (F X : SpinCutMatrix (Site L)) (hF : F.IsHermitian), X.IsHermitian →
        F∈spinCutAlgebra ((spinLightConeBall b i (ρ+2*(ℓ+1)):Set (Site L))ᶜ) →
        X∈spinCutAlgebra (cutTermSupport j:Set (Site L)) →
        X∈spinCutAlgebra (spinLightConeBall b x r₀:Set (Site L)) → ‖X‖≤1 →
      ∀ (u s h k D B a : ℝ),0≤h → u∈Icc (0:ℝ) 1 → u≤s → s≤1 → s-u≤h →
        ρ<2*(tfimCutGraph L b).dist i x → 0≤k → 2≤D → 2*(k+c)≤c*D → 0≤B → 0<a →
      ∀ (U : ℝ→ExteriorLROp (Site L)) (CL α : ℝ),0≤CL → 0<α →
        exteriorLRBothOrientations L b U CL α → star (U u)*U u=1 →
      let Kp := disorderedManuscriptK K
      let gp := disorderedManuscriptG g
      let J := exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)
      let Q := exteriorTiltTrimHamiltonian J (exteriorTiltPhysicalTerm Kp gp) F s u
      let hQ := exterior_tilt_trim_hermitian J (exteriorTiltPhysicalTerm Kp gp) F s u hF
        (fun j v=>cutTerm_isHermitian (Kp v) (gp v) j)
      let Ω := gaussianVectorizeEquiv _ (gibbsSqrt Q hQ)
      let N := U u*exteriorTiltVacuumComplement i*star (U u)
      let r := R/40
      let cR := R/8
      let O₀ := (exteriorLRPairedMap (Site L)).symm
        (exteriorLRPairedTwirl (spinLightConeBall b i r) N)
      let d := CL*Real.exp (-α*Real.sqrt (Real.sqrt (r:ℝ)))
      let e := exteriorTiltActualCentralError b i (Kp u) (gp u) r cR O₀
      let Δ := exteriorTiltActualCentralScreen b i (Kp u) (gp u) d r cR O₀
      let E := exteriorTiltRemovedMatrix Kp gp i ρ ℓ j s u
      let ε := exteriorTiltClockSlabCoeff M C c D r₀ B a ℓ
      let Tx := exteriorTiltPhysicalTx b (Kp u) (gp u) k x r₀ X
      max |Kp u| |gp u|≤M → exteriorThermalHeatRate (Kp u) (gp u)≤k →
      exteriorTiltAtPhysicalLPPL b (Kp u) (gp u) x r₀ X B a →
      ε≤1 → ‖E‖≤1/2 → exteriorTiltReinstatementCost*‖E‖≤1/2 →
      ∀ (δ η TxM : ℝ),0≤δ → 0≤η → 0≤TxM →
      Real.exp (k*(ℓ:ℝ)/D)*(3*((ℓ:ℝ)+1)^2)*
        exteriorTiltFarFixedClockCoefficient (Kp u) (gp u) d e≤δ →
      ‖Tx‖≤TxM → ‖exteriorTiltCLMComm N Tx‖≤η →
      ‖N ((exteriorNormalizedGibbsSource hQ X-Tx) Ω)‖≤
        (2*ε+(2*(1+TxM)+1)*(exteriorTiltReinstatementCost*‖E‖))*‖N Ω‖+
          (2+(1+TxM))*(2*δ*exteriorTiltClockPrefix r₀ B a)+(3+(1+TxM))*Δ+η := by
  obtain ⟨C,c,hC,hc,h606⟩ := exterior_tilted_actual_606 M hM
  refine ⟨C,c,hC,hc,?_⟩
  intro L b K g hK hg i x R ρ ℓ r₀ hR hρ hℓ hr₀ hℓ₀ j hx hJ F X hF hXH hFc hXs hX hXn
    u s h k D B a hh hu hus hs hDiff hFar hk hD hKD hB ha U CL α hCL hα hLR hUU
    Kp gp J Q hQ Ω N r cR O₀ d e Δ E ε Tx hKg hHeat hLPPL hε₁ hE hEc δ η TxM hδ hη hTxM hClock hTx hComm
  let F₀ := exteriorTiltKeptField Kp gp i ρ ℓ j F s u
  let H := hamiltonian L b (Kp u) (gp u)
  let hH := hamiltonian_isHermitian L b (Kp u) (gp u)
  obtain ⟨hEq,hF₀,hEh,hF₀c,hF₀x,hEs,hXc,hfar,_⟩ :=
    exterior_tilted_cubic_slab_far_fields K g hK hg i x R ρ ℓ hR hρ hℓ j hx F hF hFc
      u s h hh hu.1 hus hs hDiff hFar X hXs hJ
  have hr : 0<r := by unfold r; omega
  have hrc : r≤cR := by unfold r cR; omega
  let eMap := exteriorLRPairedMap (Site L)
  let O := eMap.symm N
  obtain ⟨hO,hOC,hN,hd,hO₀n⟩ := exterior_tilted_physical_defect_cut b i r hr U CL α u hCL hα hLR hu hUU
  have hN_eq : eMap O=N := eMap.apply_symm_apply N
  let f := exteriorTiltClockSourceBound M r₀ B a ℓ
  have hf : 0≤f := by unfold f exteriorTiltClockSourceBound; positivity
  have hsCut := exterior_tilted_uniform_normalized_source_cut M hM L b (Kp u) (gp u) hKg x r₀ ℓ hr₀ hℓ₀
    X F₀ hF₀ hX hXn hF₀x B a hB ha hLPPL
  have h6 := h606 L b (Kp u) (gp u) hKg i x r cR r₀ ℓ hrc hr₀ hfar k D hk hHeat hD hKD
    O O₀ hO d hd hOC F₀ X hF₀ hXH hF₀c hF₀x hX hXn B a hB ha hLPPL δ f hδ hf hClock hsCut
  let M₀ := 1+TxM
  let pp := exteriorTiltClockPrefix r₀ B a
  have hp : 0≤pp := by
    unfold pp exteriorTiltClockPrefix exteriorThermalSourcePrefactor
    have ha₀ : 0<min a (1/4:ℝ)/2 := by positivity
    exact div_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha₀.le)))
  have hε : 0≤ε := by
    unfold ε exteriorTiltClockSlabCoeff
    change 0≤f+_+_
    exact add_nonneg (add_nonneg hf (by positivity)) (by positivity)
  have hb : ‖exteriorNormalizedGibbsSource (hH.add hF₀) X-Tx‖≤M₀ :=
    (norm_sub_le ..).trans (add_le_add ((exterior_normalized_source_norm (hH.add hF₀) X).trans hXn) hTx)
  have h6' : let v := gaussianVectorizeEquiv _ (gibbsSqrt (H+F₀) (hH.add hF₀))
      ‖(exteriorNormalizedGibbsSource (hH.add hF₀) X-Tx) (N v)‖≤ε*‖N v‖+2*δ*pp := by
    dsimp only at h6
    rw [hN_eq] at h6
    refine h6.trans_eq ?_
    unfold ε exteriorTiltClockSlabCoeff pp exteriorTiltClockPrefix f
    ring
  have h7 := exterior_tilted_actual_607_of_collar b (Kp u) (gp u) i r cR hrc O O₀ hO
    F₀ E X hF₀ hEh d hd hOC hF₀c hEs hXc Tx ε (2*δ*pp) η M₀
    hε hε₁ (by positivity) hη (by unfold M₀; positivity) hXn hE hEc
    (by simpa only [←hN_eq] using hComm) hb (by simpa only [←hN_eq] using h6')
  rw [hN_eq] at h7
  have hRel := exterior_tilt_relabel_slab_residual Q ((H+F₀)+E) hQ ((hH.add hF₀).add hEh) hEq N Tx X
  change ‖N ((exteriorNormalizedGibbsSource hQ X-Tx) Ω)‖≤_
  rw [hRel.1,hRel.2]
  exact h7

end TFIMCKG
