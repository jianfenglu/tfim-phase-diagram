module
public import TFIMCKG.OrderedPeriodicActualBudget
public import TFIMCKG.OrderedPeriodicNeighborWave
public import TFIMCKG.OrderedInsetTypedWaveBridge
public import TFIMCKG.OrderedInsetWaveBarrierEndpoint
public import TFIMCKG.OrderedNeighborScaleSelection

/-! Native periodic strict-ordered endpoint. The only external input
beyond the stated strict-ordered pinned magnetization and line-response
hypotheses is the explicit centered free-box equilibrium arm estimate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

theorem orderedPeriodic_param_budget_eq
    (b r R : ℕ) (m U C c : ℝ) :
    orderedPeriodicConcreteBudget b r R m U C c +
      4*Real.exp (-(m*(b:ℝ)^2/4)^2/(2*(((8*r+1:ℕ):ℝ)^2*(b:ℝ)^2))) =
      orderedNeighborResidual (2*(U+C*(Nat.factorial 3:ℝ)/c^3)) m r +
        orderedNeighborFixedRBudget U (m/(40*((2*R+1)^2:ℕ))) m
          (((8*r+1:ℕ):ℝ)^2) b := by
  by_cases h : b=0
  · subst b
    simp [orderedPeriodicConcreteBudget,orderedNeighborResidual,orderedNeighborFixedRBudget] <;> ring
  · have hb : (b:ℝ)≠0 := by exact_mod_cast h
    have hD : (((8*r+1:ℕ):ℝ)^2)≠0 := by positivity
    unfold orderedPeriodicConcreteBudget orderedNeighborResidual orderedNeighborFixedRBudget
    have hExp :
        -(m*(b:ℝ)^2/4)^2/(2*(((8*r+1:ℕ):ℝ)^2*(b:ℝ)^2)) =
          -(m^2*(b:ℝ)^2/(32*(((8*r+1:ℕ):ℝ)^2))) := by
      field_simp <;> ring
    have hShort : -(m*(b:ℝ)^2/(40*((2*R+1)^2:ℕ))) =
        -(m/(40*((2*R+1)^2:ℕ)))*(b:ℝ)^2 := by ring
    rw [hExp,hShort]
    push_cast
    ring

theorem orderedPeriodic_waves_from_reference_meshes
    (L B A r R U F : ℕ) (K g m C₀ C c ε : ℝ)
    (hB : 0<B) (hr : 0<r) (hrB : r≤B) (hrR : r≤R) (hRB : R≤B)
    (hU : 1≤U) (hF : 1≤F) (hA : 24*max U F+4≤A)
    (hL : 32*B≤L) (hSize : 8*(A*B+1)≤L)
    (hK : 0≤K) (hg : 0<g) (hm : 0<m) (hm₁ : 3*m/4≤1)
    (hC₀ : 0≤C₀) (hC : 0≤C) (hc : 0<c)
    (hSeed : ∀ᶠ M : ℕ in atTop, fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g)
      (orderedReferenceCenteredShortMissing R M r (0 : Fin (M+1)))≤1-3*m/4)
    (hAnnFace : ∀ᶠ M : ℕ in atTop,
      (∀ s,r≤s→s≤12*B→OrderedMeshAnnulusEstimate U s M K g C₀) ∧
      (∀ s,r≤s→s≤12*B→OrderedMeshOutgoingEstimate F s M K g C c))
    (hε : orderedNeighborResidual (2*(C₀+C*(Nat.factorial 3:ℝ)/c^3)) m r +
        orderedNeighborFixedRBudget C₀ (m/(40*((2*R+1)^2:ℕ))) m (((8*r+1:ℕ):ℝ)^2) B≤ε) :
    OrderedTypedSeparatedWave L .periodic K g B (4*orderedInsetBandWidth L B-1) (L/4) A ε := by
  let w := orderedInsetBandWidth L B
  let n := 4*w-1
  let o := L/4
  obtain ⟨hw,hGap,hWrap,hLo,hHi,hWidth⟩ := orderedInsetConcrete_scale L B (A*B) hB hL hSize
  have hN : n+1=4*w := by unfold n; omega
  have hHi' : o+B*(n+1)+A*B<L := by rw [hN]; exact hHi
  have hFit : o+B*(n+1)≤L := by omega
  have hSpace : 2*(A*B)+3≤L := by omega
  letI : NeZero L := ⟨by omega⟩
  intro S hS
  filter_upwards [hSeed,hAnnFace] with M hSeed hAnnFace
  have hExterior := orderedPeriodic_actualExternalBudget_from_mesh n B o A r R U F K g m C₀ C c
    hB hr hrB hrR hRB hU hF hA hFit hLo hHi' hSpace hK hg hm hm₁ hC₀ hC hc
    hSeed hAnnFace.1 hAnnFace.2
  let ε₀ := orderedPeriodicConcreteBudget B r R m C₀ C c
  have hε₀ : 0≤ε₀ := by unfold ε₀ orderedPeriodicConcreteBudget; positivity
  have hW := orderedPeriodic_actualSeparated_closed L M n B o A r K g m ε₀
    hB hr hrB (by omega) hFit hLo hHi' hK hg hm hε₀ hExterior S hS
  refine hW.trans ?_
  apply pow_le_pow_left₀ (by positivity)
  exact (orderedPeriodic_param_budget_eq B r R m C₀ C c).le.trans hε

theorem tfim_CKG_periodic_exponential_of_centered_free_seed
    (K g u m : ℝ) (rStatic : ℕ) (hu : 0≤u) (huK : u<K) (hg : 0<g)
    (hm : 0<m) (hm₁ : 3*m/4≤1)
    (hmag : ∀ n k : ℕ,∀ x∈Set.Icc u K,∀ y (i : ℕ),i≤k+1 →
      m<rectPinMean n k x g (rectPinColumn n k y i))
    (hI : (∫ t in (0:ℝ)..K,orderedCanonicalLineResponse rStatic K g t)≤(2*m^2*(K-u))/8)
    (hSeed : OrderedCenteredFreeSeedSupplier K g m) :
    OrderedGaussianExponentialSlowdown .periodic K g := by
  obtain ⟨U,F,rMin,C₀,C,c,hU,hF,hMin,hC₀,hC,hc,hRef⟩ :=
    orderedMeshReferenceEventually K g u m rStatic hu huK hg hm hmag hI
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
    hB' (by omega) hrB hrR hRB hU hF le_rfl hL₁ hL₂ (hu.trans huK.le) hg hm hm₁
    hC₀.le hC.le hc hSeed' (hRef r (12*B) hrMin) (hBudget B le_rfl)
  have hw : 0<orderedInsetBandWidth L B := by
    have h := (orderedInsetConcrete_scale L B (A*B) hB' hL₁ hL₂).1
    omega
  exact orderedInset_wave_of_typed L .periodic K g (hu.trans huK.le) hg B _
    (L/4) A hw q hq.le hW

end TFIMCKG
