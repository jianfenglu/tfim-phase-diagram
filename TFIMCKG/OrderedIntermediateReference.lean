module
public import TFIMCKG.OrderedIntermediateAnnulus
public import TFIMCKG.OrderedPeriodicReferenceMeshes

/-! Combine the target-coupling annulus with the separately transferred outgoing arms on a common mesh. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval
set_option maxHeartbeats 1000000

theorem orderedMeshReferenceEventually_from_intermediate    (K g u v m : ℝ) (rStatic : ℕ) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<g) (hm : 0<m)
    (hmag : ∀ n k : ℕ,∀ x∈Set.Icc u v,∀ y (i : ℕ),i≤k+1 →
      m<rectPinMean n k x g (rectPinColumn n k y i))
    (hI : (∫ t in (0:ℝ)..v,orderedCanonicalLineResponse rStatic v g t)≤(2*m^2*(v-u))/8) :
    ∃ U F rMin : ℕ,∃ C₀ C c : ℝ,
      1≤U ∧ 1≤F ∧ 16≤rMin ∧ 0<C₀ ∧ 0<C ∧ 0<c ∧
      ∀ r T : ℕ,rMin≤r → ∀ᶠ M : ℕ in atTop,
        (∀ s,r≤s→s≤T→OrderedMeshAnnulusEstimate U s M K g C₀) ∧
        (∀ s,r≤s→s≤T→OrderedMeshOutgoingEstimate F s M K g C c) := by
  obtain ⟨A,hA,hLaw⟩ :=
    orderedAnnulus_mesh_uniform_polynomial_from_intermediate rStatic K g u v m hu huv hvK hg hm hmag hI
  obtain ⟨C₀,hC₀,hLarge⟩ := hLaw 3
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp hLarge
  obtain ⟨F,c,C,hF,hc,hC,hFace⟩ :=
    orderedDyadic_outgoingFace_eventually_free rStatic v g u m hu huv hg hm hmag hI
  let rMin := max 16 r₀
  refine ⟨A+1,F,rMin,C₀,C,c,by omega,hF,le_max_left _ _,hC₀,hC,hc,?_⟩
  intro r T hr
  have hM : ∀ᶠ M : ℕ in atTop,∀ s∈Finset.Icc r T,
      OrderedMeshAnnulusEstimate (A+1) s M K g C₀ ∧ OrderedMeshOutgoingEstimate F s M K g C c := by
    refine (Filter.eventually_all_finset (Finset.Icc r T)).mpr ?_
    intro s hs
    have hrs := (Finset.mem_Icc.mp hs).1
    have hs₀ := (le_max_right 16 r₀).trans (hr.trans hrs)
    have hs₁ := (le_max_left 16 r₀).trans (hr.trans hrs)
    refine (hr₀ s hs₀).and ( (hFace s hs₁).mono ?_ )
    intro M hM
    exact (orderedMeshFaceArmFailure_of_lower_coupling orderedRectBondSrc orderedRectBondDst
      (orderedDyadicFaceSource F s) (orderedDyadicFaceTarget F s) M (hu.trans huv.le) hvK hg).trans hM
  filter_upwards [hM] with M hM
  exact ⟨fun s hs hT=>(hM s (Finset.mem_Icc.mpr ⟨hs,hT⟩)).1,
    fun s hs hT=>(hM s (Finset.mem_Icc.mpr ⟨hs,hT⟩)).2⟩

end TFIMCKG
