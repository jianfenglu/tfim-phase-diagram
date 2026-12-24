module
public import TFIMCKG.OrderedPeriodicReferenceMeshes
public import TFIMCKG.OrderedOpenOneBoxBudget
public import TFIMCKG.OrderedOpenNeighborFit
public import TFIMCKG.OrderedOpenExteriorContext
public import TFIMCKG.OrderedPeriodicActualBudget

/-! Concrete same-law exterior budget from the three exact static
reference tests. In particular, no measured sign or eventual CKG
estimate occurs in the assumptions. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedOpen_referenceBlock_from_mesh
    {L M : ℕ} (n b o A r R U F : ℕ) (K g m C₀ C c : ℝ)
    (hb : 0<b) (hr : 0<r) (hrb : r≤b) (hrR : r≤R) (hRb : R≤b)
    (hU : 1≤U) (hF : 1≤F) (hA : 24*max U F+4≤A)
    (hFit : o+b*(n+1)≤L) (hLo : A*b≤o) (hHi : o+b*(n+1)+A*b<L)
    (hSpace : 2*(A*b)+3≤L)
    (hSeed : fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g)
      (orderedReferenceCenteredShortMissing R M r (0 : Fin (M+1)))≤1-3*m/4)
    (hAnn : ∀ s,r≤s→s≤12*b→OrderedMeshAnnulusEstimate U s M K g C₀)
    (hFace : ∀ s,r≤s→s≤12*b→OrderedMeshOutgoingEstimate F s M K g C c)
    (i : OrderedRectBond n n) (t : Bool) :
    OrderedOpenNativeBlockReference L M K g m C₀ C c
      (orderedOpenNeighborRegion M L n b o A hb hFit i)
      (orderedInsetIndexBlocks L b n o i t) r (12*b) R U F := by
  have hA₁ : 1≤A := by omega
  have hAb : b≤A*b := by simpa using Nat.mul_le_mul_right b hA₁
  have hMesh (s : ℕ) (hs : s≤12*b) :=
    orderedNeighborActualFit_arithmetic (max U F) A b r R s
      (hU.trans (le_max_left _ _)) hA hRb hrb hs
  have hNear (x : Site L) (hx : x∈orderedInsetIndexBlocks L b n o i t) (s : ℕ) (hs : s≤12*b) :=
    orderedOpenNeighbor_contains_local_radii L M n b o A r R U F hb hr hrb hRb hU hF hA hFit
      i t x hx s hs
  have hU' (s : ℕ) : U*s≤2*max U F*s := by
    have hu : U≤max U F := le_max_left _ _
    have hm : U≤2*max U F := by omega
    exact Nat.mul_le_mul_right s hm
  have hF' (s : ℕ) : orderedDyadicFaceDepth F s≤2*max U F*s := by
    unfold orderedDyadicFaceDepth
    exact Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 (le_max_right U F))
  have hSite : ∀ x∈orderedInsetIndexBlocks L b n o i t, OrderedOpenCenterFits x (A*b) := by
    intro x hx
    exact orderedOpenNeighbor_measurement_fits L b (n+1) o A (A*b) hb le_rfl hA₁ hLo hHi
      (if t then orderedRectBondDst i else orderedRectBondSrc i) x hx
  refine ⟨hrR,?_,?_,hSeed,hU,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact orderedOpenCenterFits_mono (hSite x hx) (hRb.trans hAb)
  · intro x hx
    exact (hNear x hx 0 (Nat.zero_le _)).1
  · intro x hx s hs hT
    have hh := (hMesh s hT.le).1
    have hNum := hU' s
    exact orderedOpenCenterFits_mono (hSite x hx) (by omega)
  · intro x hx s hs hT
    exact (hNear x hx s hT.le).2.1
  · exact fun s hs hT=>hAnn s hs hT.le
  · intro x hx s hs hT
    have hh := (hMesh s hT.le).1
    have hNum := hF' s
    exact orderedOpenCenterFits_mono (hSite x hx) (by omega)
  · intro x hx s hs hT
    exact (hNear x hx s hT.le).2.2
  · exact fun s hs hT=>hFace s hs hT.le

theorem orderedOpen_actualExternalBudget_from_mesh
    {L M : ℕ} (n b o A r R U F : ℕ) (K g m C₀ C c : ℝ)
    (hb : 0<b) (hr : 0<r) (hrb : r≤b) (hrR : r≤R) (hRb : R≤b)
    (hU : 1≤U) (hF : 1≤F) (hA : 24*max U F+4≤A)
    (hFit : o+b*(n+1)≤L) (hLo : A*b≤o) (hHi : o+b*(n+1)+A*b<L)
    (hSpace : 2*(A*b)+3≤L)
    (hK : 0≤K) (hg : 0<g) (hm : 0<m) (hm₁ : 3*m/4≤1)
    (hC₀ : 0≤C₀) (hC : 0≤C) (hc : 0<c)
    (hSeed : fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g)
      (orderedReferenceCenteredShortMissing R M r (0 : Fin (M+1)))≤1-3*m/4)
    (hAnn : ∀ s,r≤s→s≤12*b→OrderedMeshAnnulusEstimate U s M K g C₀)
    (hFace : ∀ s,r≤s→s≤12*b→OrderedMeshOutgoingEstimate F s M K g C c) :
    OrderedOpenNativeExteriorContext L M n b o A r K g m
      (orderedPeriodicConcreteBudget b r R m C₀ C c) hb hr hrb (by omega) hFit := by
  let B := U*(6*b)
  have hB : B≤A*b := by
    have h := le_max_left U F
    have h₁ : 6*U≤A := by omega
    have h₂ := Nat.mul_le_mul_right b h₁
    unfold B
    rw [show U*(6*b)=6*U*b by ring]
    exact h₂
  have hBL : 2*B+3≤L := by omega
  have h₀ : 6*b≤B := by unfold B; simpa only [one_mul] using Nat.mul_le_mul_right (6*b) hU
  have hj : r≤6*b := by omega
  have hT : r≤12*b := by omega
  let center := fun i : OrderedRectBond n n=>orderedPhysicalAnchorCoord b o i hb hFit
  let S := orderedOpenNeighborRegion M L n b o A hb hFit
  let blocks := orderedInsetIndexBlocks L b n o
  have hCard (i : OrderedRectBond n n) (t : Bool) : ((blocks i t).card:ℝ)=(b:ℝ)^2 := by
    exact_mod_cast orderedMeasuredBlock_card_exact L b (n+1) o hFit
      (if t then orderedRectBondDst i else orderedRectBondSrc i)
  intro i P hP hPos
  have hCenter (z : FKTrotterVertex L M) :
      orderedTrotterSupMetric .free (orderedOpenSeamPoint L M (center i)) z≤B→z∈S i := by
    intro h
    exact h.trans hB
  have hChart : OrderedOpenCenterFits (center i) B :=
    orderedOpenCenterFits_mono (orderedOpenNeighbor_anchor_fits b o A hb hFit hLo hHi i) hB
  exact orderedOpenNative_neighbor_oneBox_of_references h₀ K g m C₀ C c ((b:ℝ)^2) _
    hK hg hm hm₁ hC₀ hC hc (by positivity) hr hT (S i) (center i) hChart (blocks i) (hCard i)
    P hP hPos hCenter (hAnn (6*b) hj (by omega))
    (orderedOpen_referenceBlock_from_mesh n b o A r R U F K g m C₀ C c hb hr hrb hrR hRb
      hU hF hA hFit hLo hHi hSpace hSeed hAnn hFace i)

end TFIMCKG
