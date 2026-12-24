module
public import TFIMCKG.ExteriorTiltedCubicMeshRates
public import TFIMCKG.ExteriorTiltedUniformSourceCut
public import TFIMCKG.ExteriorTiltedPhysicalDefectCut
public import TFIMCKG.ExteriorTiltedTransportDistance

/-! Actual per-copy active-source estimates for the literal manuscript
cubic slab. The near estimate does not delete terms; the far estimate
deletes and restores exactly the same matrix E. The named clock and
transport bounds are the specific previous physical interfaces. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator

def exteriorTiltClockSourceBound (M : ℝ) (r : ℕ) (B a : ℝ) (ℓ : ℕ) : ℝ :=
  (2*sechExpMoment Real.pi)^2*(2+10*(2*(r:ℝ)+1)^2*M)*
    Real.exp (-(exteriorTiltMinVelocityFraction M/2)*(ℓ:ℝ))+(B/2)*Real.exp (-(a/2)*(ℓ:ℝ))

def exteriorTiltClockPrefix (r : ℕ) (B a : ℝ) : ℝ :=
  let a₀ := min a (1/4:ℝ)/2
  let C₀ := Real.exp (a₀*(r:ℝ))+B/2+exteriorThermalSourcePrefactor/2+8
  C₀/(1-Real.exp (-a₀))

def exteriorTiltClockSlabCoeff (M C c D : ℝ) (r : ℕ) (B a : ℝ) (ℓ : ℕ) : ℝ :=
  let a₀ := min a (1/4:ℝ)/2
  let u := exteriorTiltClockPrefix r B a
  let heat := (C*(1+2/(c/4)+2/(c/4)^2))*Real.exp (-(c/4)*(ℓ:ℝ))
  exteriorTiltClockSourceBound M r B a ℓ+2*heat*u+
    2*(u*Real.exp a₀)*Real.exp (-a₀*Real.sqrt (Real.sqrt ((ℓ:ℝ)/D)))

def exteriorTiltPhysicalTx {L : ℕ} (b : Boundary) (K g k : ℝ)
    (x : Site L) (r : ℕ) (X : SpinCutMatrix (Site L)) : ExteriorLROp (Site L) :=
  let rj := exteriorDyadicRadius r
  let h := hamiltonian_isHermitian L b K g
  let P j := exteriorDoubledHeatEuclidean h (exteriorTFIMRegionalProposal L (spinLightConeBall b x (rj j)))
    (Real.exp (k*(1+(rj j:ℝ))^4))
  ∑' j,purificationTransportTerm (exteriorNormalizedGibbsSource h X) P j

def exteriorTiltAtPhysicalLPPL {L : ℕ} (b : Boundary) (K g : ℝ)
    (x : Site L) (r : ℕ) (X : SpinCutMatrix (Site L)) (B a : ℝ) : Prop :=
  let Q := hamiltonian L b K g
  let h := hamiltonian_isHermitian L b K g
  ∀ j : ℕ,
    let e := exteriorRegisterReindex (spinRegisterSplit (spinLightConeBall b x (exteriorDyadicRadius r j)))
    exteriorTiltTestEnvelope (e Q) (physicalEmbedding_hermitian e.toStarAlgHom h) (e X)
      (B*Real.exp (-a*(exteriorDyadicRadius r j:ℝ)))

set_option maxHeartbeats 1700000 in
theorem exterior_tilted_cubic_slab_near_active (M : ℝ) (hM : 0≤M) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧
    ∀ (L : ℕ) (b : Boundary) (K g : ℝ) (i x : Site L) (R ρ ℓ r₀ : ℕ),
    80≤R → R≤2*ρ → 16*(ℓ+1)≤R → 0<r₀ → 2*(r₀+1)≤R/8 →
    ∀ (F X : SpinCutMatrix (Site L)) (hF : F.IsHermitian),X.IsHermitian →
      F∈spinCutAlgebra ((spinLightConeBall b i (ρ+2*(ℓ+1)):Set (Site L))ᶜ) →
      X∈spinCutAlgebra (spinLightConeBall b x r₀:Set (Site L)) → ‖X‖≤1 →
    ∀ (u s k D B a : ℝ),
      2*(tfimCutGraph L b).dist i x≤ρ → 0≤k → 2≤D → 2*(k+c)≤c*D → 0≤B → 0<a →
      let Kp := disorderedManuscriptK K
      let gp := disorderedManuscriptG g
      let J := exteriorTiltLabelsMeeting b (spinLightConeBall b i ρ)
      let Q := exteriorTiltTrimHamiltonian J (exteriorTiltPhysicalTerm Kp gp) F s u
      let hQ := exterior_tilt_trim_hermitian J (exteriorTiltPhysicalTerm Kp gp) F s u hF
        (fun j t=>cutTerm_isHermitian (Kp t) (gp t) j)
      let Ω := gaussianVectorizeEquiv _ (gibbsSqrt Q hQ)
      max |Kp u| |gp u|≤M →
      exteriorThermalHeatRate (Kp u) (gp u)≤k →
      exteriorTiltAtPhysicalLPPL b (Kp u) (gp u) x r₀ X B a →
      ∀ N : ExteriorLROp (Site L),‖N‖≤1 →
      ‖N ((exteriorNormalizedGibbsSource hQ X-exteriorTiltPhysicalTx b (Kp u) (gp u) k x r₀ X) Ω)‖≤
        exteriorTiltClockSlabCoeff M C c D r₀ B a (R/8) := by
  obtain ⟨C,c,hC,hc,hNear⟩ := exterior_tilted_near_physical_clock M hM
  refine ⟨C,c,hC,hc,?_⟩
  intro L b K g i x R ρ ℓ r₀ hR hρ hℓ hr₀ hℓ₀ F X hF hXH hFc hX hXn
    u s k D B a hG hk hD hKD hB ha Kp gp J Q hQ Ω hM' hHeat hLPPL N hN
  let F₀ := F+∑j,if j∈J then 0 else exteriorTiltPhysicalTerm Kp gp j s-exteriorTiltPhysicalTerm Kp gp j u
  obtain ⟨hF₀,hFcut,hEq⟩ := exterior_tilted_cubic_slab_near_field K g i x R ρ ℓ hR hρ hℓ F hF hFc u s hG
  let H := hamiltonian L b (Kp u) (gp u)
  let hH := hamiltonian_isHermitian L b (Kp u) (gp u)
  let Tx := exteriorTiltPhysicalTx b (Kp u) (gp u) k x r₀ X
  let f := exteriorTiltClockSourceBound M r₀ B a (R/8)
  have hf : 0≤f := by unfold f exteriorTiltClockSourceBound; positivity
  have hSource := exterior_tilted_uniform_normalized_source_cut M hM L b (Kp u) (gp u)
    hM' x r₀ (R/8) hr₀ hℓ₀ X F₀ hF₀ hX hXn hFcut B a hB ha hLPPL
  have hActual := hNear L b (Kp u) (gp u) hM' x r₀ (R/8) hr₀ k D hk hHeat hD hKD
    F₀ X hF₀ hXH hFcut hX hXn B a hB ha hLPPL N hN f hf hSource
  have hRel := (exterior_tilt_relabel_slab_residual Q (H+F₀) hQ (hH.add hF₀) hEq N Tx X).2
  change ‖N ((exteriorNormalizedGibbsSource hQ X-Tx) Ω)‖≤_
  rw [hRel]
  refine hActual.trans_eq ?_
  unfold exteriorTiltClockSlabCoeff exteriorTiltClockPrefix f
  ring

end TFIMCKG
