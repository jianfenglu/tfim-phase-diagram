module
public import TFIMCKG.OrderedPeriodicReferenceMeshes
public import TFIMCKG.OrderedPeriodicOneBoxBudget
public import TFIMCKG.OrderedPeriodicNeighborFit
public import TFIMCKG.OrderedPeriodicExteriorContext

/-! Concrete same-law exterior budget from the three exact static
reference tests. In particular, no measured sign or eventual CKG
estimate occurs in the assumptions. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedPeriodic_referenceBlock_from_mesh
    {L M : ℕ} [NeZero L] (n b o A r R U F : ℕ) (K g m C₀ C c : ℝ)
    (hb : 0<b) (hr : 0<r) (hrb : r≤b) (hrR : r≤R) (hRb : R≤b)
    (hU : 1≤U) (hF : 1≤F) (hA : 24*max U F+4≤A)
    (hFit : o+b*(n+1)≤L) (hLo : A*b≤o) (hHi : o+b*(n+1)+A*b<L)
    (hSpace : 2*(A*b)+3≤L)
    (hSeed : fkFreeAverage fkTrotterSrc fkTrotterDst (fkTrotterCoupling K g)
      (orderedReferenceCenteredShortMissing R M r (0 : Fin (M+1)))≤1-3*m/4)
    (hAnn : ∀ s,r≤s→s≤12*b→OrderedMeshAnnulusEstimate U s M K g C₀)
    (hFace : ∀ s,r≤s→s≤12*b→OrderedMeshOutgoingEstimate F s M K g C c)
    (i : OrderedRectBond n n) (t : Bool) :
    OrderedPeriodicBlockReference L M K g m C₀ C c
      (orderedPeriodicNeighborRegion M L n b o A hb hFit i)
      (orderedInsetIndexBlocks L b n o i t) r (12*b) R U F := by
  have hA₁ : 1≤A := by omega
  have hAb : b≤A*b := by simpa using Nat.mul_le_mul_right b hA₁
  have hMesh (s : ℕ) (hs : s≤12*b) :=
    orderedNeighborActualFit_arithmetic (max U F) A b r R s
      (hU.trans (le_max_left _ _)) hA hRb hrb hs
  have hNear (x : Site L) (hx : x∈orderedInsetIndexBlocks L b n o i t) (s : ℕ) (hs : s≤12*b) :=
    orderedPeriodicNeighbor_contains_local_radii L M n b o A r R U F hb hr hrb hRb hU hF hA hFit
      i t x hx s hs
  have hU' (s : ℕ) : U*s≤2*max U F*s := by
    have hu : U≤max U F := le_max_left _ _
    have hm : U≤2*max U F := by omega
    exact Nat.mul_le_mul_right s hm
  have hF' (s : ℕ) : orderedDyadicFaceDepth F s≤2*max U F*s := by
    unfold orderedDyadicFaceDepth
    exact Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 (le_max_right U F))
  refine ⟨hrR,by omega,?_,?_,hSeed,hU,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact orderedPeriodicNeighbor_seam_margin_for_local_seed L b (n+1) o A R hb hRb hA₁
      hLo hHi (if t then orderedRectBondDst i else orderedRectBondSrc i) x hx
  · intro x hx
    exact (hNear x hx 0 (Nat.zero_le _)).1
  · intro s hs hT
    have hx := (hMesh s hT.le).1
    have hNum := hU' s
    omega
  · intro x hx s hs hT
    exact (hNear x hx s hT.le).2.1
  · exact fun s hs hT=>hAnn s hs hT.le
  · intro s hs hT
    have hx := (hMesh s hT.le).1
    have hNum := hF' s
    omega
  · intro x hx s hs hT
    exact (hNear x hx s hT.le).2.2
  · exact fun s hs hT=>hFace s hs hT.le

def orderedPeriodicConcreteBudget (b r R : ℕ) (m U C c : ℝ) : ℝ :=
  U/((6*b:ℕ):ℝ)^3 + 2*Real.exp (-(m*(b:ℝ)^2/(40*((2*R+1)^2:ℕ)))) +
    2*(8*(2*(U+C*(Nat.factorial 3:ℝ)/c^3)/(r:ℝ)^3)/m)

theorem orderedPeriodic_actualExternalBudget_from_mesh
    {L M : ℕ} [NeZero L] (n b o A r R U F : ℕ) (K g m C₀ C c : ℝ)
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
    OrderedPeriodicNativeExteriorContext L M n b o A r K g m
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
  let S := orderedPeriodicNeighborRegion M L n b o A hb hFit
  let blocks := orderedInsetIndexBlocks L b n o
  have hCard (i : OrderedRectBond n n) (t : Bool) : ((blocks i t).card:ℝ)=(b:ℝ)^2 := by
    exact_mod_cast orderedMeasuredBlock_card_exact L b (n+1) o hFit
      (if t then orderedRectBondDst i else orderedRectBondSrc i)
  intro i P hP hPos
  have hCenter (z : FKTrotterVertex L M) :
      orderedTrotterSupMetric .periodic (orderedTorusSeamPoint L M (center i)) z≤B→z∈S i := by
    intro h
    exact h.trans hB
  exact orderedPeriodic_neighbor_oneBox_of_references hBL h₀ K g m C₀ C c ((b:ℝ)^2) _
    hK hg hm hm₁ hC₀ hC hc (by positivity) hr hT (S i) (center i) (blocks i) (hCard i)
    P hP hPos hCenter (hAnn (6*b) hj (by omega))
    (orderedPeriodic_referenceBlock_from_mesh n b o A r R U F K g m C₀ C c hb hr hrb hrR hRb
      hU hF hA hFit hLo hHi hSpace hSeed hAnn hFace i)

end TFIMCKG
