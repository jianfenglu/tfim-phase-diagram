module
public import TFIMCKG.OrderedIntermediateReference
public import TFIMCKG.OrderedPeriodicNativeExponential

/-! Native periodic slowdown with exact line calibration below the target. The centered seed is still required at the target. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval
set_option maxHeartbeats 1000000

theorem tfim_CKG_periodic_exponential_from_intermediate    (K g u v m : ℝ) (rStatic : ℕ) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<g)
    (hm : 0<m) (hm₁ : 3*m/4≤1)
    (hmag : ∀ n k : ℕ,∀ x∈Set.Icc u v,∀ y (i : ℕ),i≤k+1 →
      m<rectPinMean n k x g (rectPinColumn n k y i))
    (hI : (∫ t in (0:ℝ)..v,orderedCanonicalLineResponse rStatic v g t)≤(2*m^2*(v-u))/8)
    (hSeed : OrderedCenteredFreeSeedSupplier K g m) :
    OrderedGaussianExponentialSlowdown .periodic K g := by
  obtain ⟨U,F,rMin,C₀,C,c,hU,hF,hMin,hC₀,hC,hc,hRef⟩ :=
    orderedMeshReferenceEventually_from_intermediate K g u v m rStatic hu huv hvK hg hm hmag hI
  let A := 24*max U F+4
  let D := 2*(4*A+5)^2
  let q : ℝ := 1/4
  let ε := q^D
  have hq : 0<q := by unfold q; norm_num
  have h3 : 3*q<1 := by unfold q; norm_num
  have hε : 0<ε := by unfold ε; positivity
  classical
  let RR (r : ℕ) := Classical.choose (hSeed (max 1 r) (le_max_left _ _))
  have hR (r : ℕ) : max 1 r≤RR r := (Classical.choose_spec (hSeed (max 1 r) (le_max_left _ _))).1
  let cr (r : ℕ) : ℝ := m/(40*((2*RR r+1)^2:ℕ))
  let Csmall (r : ℕ) : ℝ := (((8*r+1:ℕ):ℝ)^2)
  obtain ⟨r,hr,hResidual,B,hB,hBudget⟩ :=
    orderedNeighbor_calibrate (2*(C₀+C*(Nat.factorial 3:ℝ)/c^3)) C₀ m ε hm hε
      rMin RR cr Csmall (by intro r; unfold cr; positivity) (by intro r; unfold Csmall; positivity)
  have hr₁ : 1≤r := (le_max_left _ _).trans hr
  have hrMin : rMin≤r := (le_max_right _ _).trans hr
  have hrR : r≤RR r := (le_max_right _ _).trans (hR r)
  have hRB : RR r≤B := (le_max_right _ _).trans hB
  have hSeed' : ∀ᶠ M : ℕ in atTop,
      fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g)
        (orderedReferenceCenteredShortMissing (RR r) M r (0 : Fin (M+1)))≤1-3*m/4 := by
    have h := (Classical.choose_spec (hSeed (max 1 r) (le_max_left _ _))).2
    simpa only [max_eq_right hr₁] using h
  have hrB : r≤B := hrR.trans hRB
  have hB' : 0<B := by omega
  let N := max (32*B) (8*(A*B+1))
  apply tfim_CKG_exponential_slowdown_of_inset_wave .periodic K g hg B hB' q hq h3 D N
  intro L hL
  have hL₁ : 32*B≤L := (le_max_left _ _).trans hL
  have hL₂ : 8*(A*B+1)≤L := (le_max_right _ _).trans hL
  have hW := orderedPeriodic_waves_from_reference_meshes L B A r (RR r) U F K g m C₀ C c ε
    hB' (by omega) hrB hrR hRB hU hF le_rfl hL₁ hL₂ (hu.trans (huv.le.trans hvK)) hg hm hm₁
    hC₀.le hC.le hc hSeed' (hRef r (12*B) hrMin) (hBudget B le_rfl)
  have hw : 0<orderedInsetBandWidth L B := by
    have h := (orderedInsetConcrete_scale L B (A*B) hB' hL₁ hL₂).1
    omega
  exact orderedInset_wave_of_typed L .periodic K g (hu.trans (huv.le.trans hvK)) hg B _
    (L/4) A hw q hq.le hW

end TFIMCKG
