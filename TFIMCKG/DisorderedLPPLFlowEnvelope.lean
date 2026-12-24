module
public import TFIMCKG.DisorderedLPPLCouplingPath
public import TFIMCKG.DisorderedLPPLMetricBridge
public import TFIMCKG.DisorderedLPPLProductSegment
public import TFIMCKG.DisorderedLPPLObservationSupport
public import TFIMCKG.ExteriorFastDynamicsEndpoint
/-! Transfer uniform actual Gibbs screening to the literal exterior tilt
hypothesis of the exact normalized-Gibbs-vector flow. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical BigOperators Kronecker Matrix Matrix.Norms.L2Operator

private theorem disorderedReindex_exterior_tilt {N : ℕ} (U : Finset (Site N))
    (V : SpinCutMatrix (SpinOutside U)) :
    exteriorRegisterReindex (spinRegisterSplit U) (spinEmbedExterior U V)=
      (1:SpinCutMatrix U)⊗ₖV := by
  ext i j
  rw [exteriorRegisterReindex_apply,spinEmbedExterior_entries,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]

private theorem disorderedExteriorTilt_hermitian {N : ℕ} (U : Finset (Site N))
    (V : SpinCutMatrix (SpinOutside U)) (hV : ((1:SpinCutMatrix U)⊗ₖV).IsHermitian) :
    V.IsHermitian := by
  let R := exteriorFirstIdleEmbedding (a:=SpinConfig U) (n:=SpinConfig (SpinOutside U))
  change star V=V
  apply (exteriorFirstIdleEmbedding_injective (a:=SpinConfig U) (n:=SpinConfig (SpinOutside U)))
  change R (star V)=R V
  rw [map_star]
  exact hV.eq

set_option maxHeartbeats 800000 in
theorem disorderedPhysicalTilt_envelope {N : ℕ} (b : Boundary) (U : Finset (Site N))
    (K g : ℝ) (X : SpinCutMatrix (Site N)) (B : ℝ)
    (hRaw : ∀ (V : SpinCutMatrix (SpinOutside U)) (hv : V.IsHermitian),
      let ρV := disorderedPhysicalPerturbedGibbs b U K g V hv
      let ρ0 := disorderedPhysicalPerturbedGibbs b U K g 0 Matrix.isHermitian_zero
      ‖(X*(ρV.matrix-ρ0.matrix)).trace‖≤B) :
    let e := exteriorRegisterReindex (spinRegisterSplit U)
    let Q := hamiltonian N b K g
    let hQ := hamiltonian_isHermitian N b K g
    exteriorTiltTestEnvelope (e Q) (physicalEmbedding_hermitian e.toStarAlgHom hQ) (e X) B := by
  intro e Q hQ V hV
  have hv := disorderedExteriorTilt_hermitian U V hV
  let ρV := disorderedPhysicalPerturbedGibbs b U K g V hv
  let ρ0 := disorderedPhysicalPerturbedGibbs b U K g 0 Matrix.isHermitian_zero
  let J := Q+spinEmbedExterior U V
  let J' := e Q+((1:SpinCutMatrix U)⊗ₖV)
  have hJ : J.IsHermitian := hQ.add (disorderedSpinEmbedExterior_hermitian U V hv)
  have hJ' : J'.IsHermitian := (physicalEmbedding_hermitian e.toStarAlgHom hQ).add hV
  have hE : e J=J' := by
    unfold J J'
    rw [map_add,disorderedReindex_exterior_tilt]
  have hρV : (gibbsDensity J' hJ').matrix=e ρV.matrix := by
    have hh := exterior_reindex_gibbs_matrix (spinRegisterSplit U) hJ
    change (partitionFunction J')⁻¹ • gibbsWeight J'=e ρV.matrix
    rw [←hE]
    exact hh
  have h0 : ρ0.matrix=(gibbsDensity Q hQ).matrix := by
    change (partitionFunction (Q+spinEmbedExterior U 0))⁻¹ • gibbsWeight (Q+spinEmbedExterior U 0)=_
    rw [map_zero,add_zero]
    rfl
  have hρ0 : (gibbsDensity (e Q) (physicalEmbedding_hermitian e.toStarAlgHom hQ)).matrix=e ρ0.matrix := by
    rw [h0]
    exact exterior_reindex_gibbs_matrix (spinRegisterSplit U) hQ
  change |(((gibbsDensity J' hJ').matrix-
    (gibbsDensity (e Q) (physicalEmbedding_hermitian e.toStarAlgHom hQ)).matrix)*e X).trace.re|≤B
  rw [hρV,hρ0,←map_sub,←map_mul,exteriorRegisterReindex_trace,Matrix.trace_mul_comm]
  exact (Complex.abs_re_le_norm _).trans (hRaw V hv)

/-! The exact path may be any product-first / fixed-field interaction path.
Only this dichotomy is needed for screening, independently of derivatives. -/
set_option maxHeartbeats 1000000 in
theorem disorderedTFIMPathLPPL_of_BG_DSS {K g C ξ : ℝ}
    (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS)
    (R₀ : ℕ) (hR₀ : 0<R₀) :
    ∃ F α : ℝ,0≤F ∧ 0<α ∧
      ∀ (N : ℕ) (b : Boundary) (J h : ℝ→ℝ) {q : Type} (i : q→Site N)
        (X : q→ℝ→SpinCutMatrix (Site N)),
        (∀ s∈Icc (0:ℝ) 1,J s=0 ∨ (0≤J s ∧ J s≤K ∧ h s=g)) →
        (∀ x,∀s∈Icc (0:ℝ) 1,
          X x s∈spinCutAlgebra (spinLightConeBall b (i x) R₀:Set (Site N))) →
        (∀ x,∀s∈Icc (0:ℝ) 1,‖X x s‖≤1) →
        exteriorTFIMPathLPPL N b J h i R₀ X F α := by
  obtain ⟨α,M,hα,hM,hLPPL⟩ :=
    disorderedPhysicalLPPL_coupling_interval hg hC hξ hBG hDSS R₀
  let F := M*Real.exp (α*(R₀:ℝ))
  have hF : 0≤F := mul_nonneg hM (Real.exp_pos _).le
  refine ⟨F,α,hF,hα,?_⟩
  intro N b J h q i X hPath hSupp hNorm s hs x j
  let r := exteriorDyadicRadius R₀ j
  let A := spinLightConeBall b (i x) R₀
  let U := spinLightConeBall b (i x) r
  have hr : R₀≤r := by
    unfold r exteriorDyadicRadius
    have hp : 0<2^j := by positivity
    have := Nat.mul_le_mul_right R₀ (show 1≤2^j from hp)
    simpa only [one_mul] using this
  have hAU : A⊆U := by
    intro y hy
    have hh := (mem_spinLightConeBall_iff_dist b (i x) y R₀).1 hy
    exact (mem_spinLightConeBall_iff_dist b (i x) y r).2 (hh.trans_le hr)
  apply disorderedPhysicalTilt_envelope
  intro V hv ρV ρ0
  rcases hPath s hs with hZero|⟨hJ,hJK,hEq⟩
  · have hAll : X x s∈spinCutAlgebra (U:Set (Site N)) :=
      exterior_spinCut_mono hAU (hSupp x s hs)
    have hFlat (a : ℝ) (ha : a=0) :
        ‖(X x s*((disorderedPhysicalPerturbedGibbs b U a (h s) V hv).matrix-
          (disorderedPhysicalPerturbedGibbs b U a (h s) 0 Matrix.isHermitian_zero).matrix)).trace‖≤
          F*Real.exp (-α*(r:ℝ)) := by
      subst a
      have h0 := disorderedProductSegment_no_influence b U (h s) V 0 hv Matrix.isHermitian_zero
        (X x s) hAll
      change (X x s*((disorderedPhysicalPerturbedGibbs b U 0 (h s) V hv).matrix-
        (disorderedPhysicalPerturbedGibbs b U 0 (h s) 0 Matrix.isHermitian_zero).matrix)).trace=0 at h0
      change ‖(X x s*((disorderedPhysicalPerturbedGibbs b U 0 (h s) V hv).matrix-
        (disorderedPhysicalPerturbedGibbs b U 0 (h s) 0 Matrix.isHermitian_zero).matrix)).trace‖≤_
      rw [h0,norm_zero]
      exact mul_nonneg hF (Real.exp_pos _).le
    exact hFlat (J s) hZero
  · let P := disorderedUnobservedSet A U
    have hSites : disorderedObservationSites U P=A := disorderedObservationSites_unobserved A U hAU
    let a₀ : U := ⟨i x,mem_spinLightConeBall_center b (i x) (hR₀.trans_le hr)⟩
    have hAnchor : a₀.1∈disorderedObservationSites U P := by
      rw [hSites]
      exact mem_spinLightConeBall_center b (i x) hR₀
    have hDiam : ∀ a∈disorderedObservationSites U P,disorderedLatticeDistance b a₀.1 a≤R₀ := by
      intro a ha
      rw [hSites] at ha
      rw [disorderedLatticeDistance_eq_graph]
      exact ((mem_spinLightConeBall_iff_dist b (i x) a R₀).1 ha).le
    have hFar : ∀ a∈disorderedObservationSites U P,∀ c∉U,r-R₀≤disorderedLatticeDistance b a c := by
      intro a ha c hc
      have hc' : r≤disorderedLatticeDistance b a₀.1 c := by
        rw [disorderedLatticeDistance_eq_graph]
        exact Nat.le_of_not_gt (fun h=>
          hc ((mem_spinLightConeBall_iff_dist b (i x) c r).2 h))
      have ht := disorderedLatticeDistance_triangle b a₀.1 a c
      have ha' := hDiam a ha
      omega
    obtain ⟨O,hO,hn⟩ := disorderedNestedObservation_of_support A U hAU (X x s) (hSupp x s hs)
    have hO' : ‖O‖≤1 := hn.le.trans (hNorm x s hs)
    have hBound :
        matrixTraceNorm (disorderedPhysicalObservationMarginal U P (ρV.matrix-ρ0.matrix))≤
          M*Real.exp (-α*((r-R₀:ℕ):ℝ)) := by
      change matrixTraceNorm (disorderedPhysicalObservationMarginal U P
        ((disorderedPhysicalPerturbedGibbs b U (J s) (h s) V hv).matrix-
         (disorderedPhysicalPerturbedGibbs b U (J s) (h s) 0 Matrix.isHermitian_zero).matrix))≤_
      rw [hEq]
      exact hLPPL (J s) hJ hJK N b U P a₀ (r-R₀) hAnchor hDiam hFar V 0 hv Matrix.isHermitian_zero
    have hTr := norm_trace_mul_le_opNorm_mul_traceNorm O
      (disorderedPhysicalObservationMarginal U P (ρV.matrix-ρ0.matrix))
    rw [disorderedPhysicalObservationMarginal_dual,hO] at hTr
    have hS : 0≤matrixTraceNorm (disorderedPhysicalObservationMarginal U P
        (ρV.matrix-ρ0.matrix)) := norm_nonneg _
    apply hTr.trans ((mul_le_of_le_one_left hS hO').trans (hBound.trans_eq ?_))
    rw [Nat.cast_sub hr]
    unfold F
    rw [mul_assoc,←Real.exp_add]
    congr 2
    ring

end TFIMCKG
