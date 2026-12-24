module
public import TFIMCKG.OrderedCenteredFreeSeedLaw
public import TFIMCKG.OrderedDyadicOutgoingFace
public import TFIMCKG.OrderedAnnulusMeshEquilibriumSupplier
public import Mathlib.Order.Filter.Finite

/-! The same mesh works for all radii in the one finite comparison
schedule. The centered free seed is the one explicitly external
equilibrium estimate here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

def OrderedCenteredFreeSeedSupplier (K g m : ℝ) : Prop :=
  ∀ r≥1,∃ R≥r, ∀ᶠ M : ℕ in atTop,
    fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g)
      (orderedReferenceCenteredShortMissing R M r (0 : Fin (M+1)))≤1-3*m/4

def OrderedMeshAnnulusEstimate (U s M : ℕ) (K g C : ℝ) : Prop :=
  OrderedUniformWireUpper (orderedAnnulusSquareS (U*s) M) (orderedAnnulusSquareD (U*s) M)
    (orderedAnnulusSquareK (U*s) M K g) (orderedAnnulusSquareFailureIndicator (U*s) M s) (C/(s:ℝ)^3)

def OrderedMeshOutgoingEstimate (F s M : ℕ) (K g C c : ℝ) : Prop :=
  orderedMeshFaceArmFailure orderedRectBondSrc orderedRectBondDst (fun _=>K) g
    (orderedDyadicFaceSource F s) (orderedDyadicFaceTarget F s) M≤C*Real.exp (-c*(s:ℝ))

theorem orderedMeshReferenceEventually
    (K g u m : ℝ) (rStatic : ℕ) (hu : 0≤u) (huK : u<K) (hg : 0<g) (hm : 0<m)
    (hmag : ∀ n k : ℕ,∀ x∈Set.Icc u K,∀ y (i : ℕ),i≤k+1 →
      m<rectPinMean n k x g (rectPinColumn n k y i))
    (hI : (∫ t in (0:ℝ)..K,orderedCanonicalLineResponse rStatic K g t)≤(2*m^2*(K-u))/8) :
    ∃ U F rMin : ℕ,∃ C₀ C c : ℝ,
      1≤U ∧ 1≤F ∧ 16≤rMin ∧ 0<C₀ ∧ 0<C ∧ 0<c ∧
      ∀ r T : ℕ,rMin≤r → ∀ᶠ M : ℕ in atTop,
        (∀ s,r≤s→s≤T→OrderedMeshAnnulusEstimate U s M K g C₀) ∧
        (∀ s,r≤s→s≤T→OrderedMeshOutgoingEstimate F s M K g C c) := by
  obtain ⟨A,hA,hLaw⟩ :=
    orderedAnnulus_mesh_uniform_polynomial_of_equilibrium rStatic K g u m hu huK hg hm hmag hI
  obtain ⟨C₀,hC₀,hLarge⟩ := hLaw 3
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp hLarge
  obtain ⟨F,c,C,hF,hc,hC,hFace⟩ :=
    orderedDyadic_outgoingFace_eventually_free rStatic K g u m hu huK hg hm hmag hI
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
    exact (hr₀ s hs₀).and (hFace s hs₁)
  filter_upwards [hM] with M hM
  exact ⟨fun s hs hT=>(hM s (Finset.mem_Icc.mpr ⟨hs,hT⟩)).1,
    fun s hs hT=>(hM s (Finset.mem_Icc.mpr ⟨hs,hT⟩)).2⟩

end TFIMCKG
