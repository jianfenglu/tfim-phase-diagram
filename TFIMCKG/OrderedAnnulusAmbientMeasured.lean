module
public import TFIMCKG.OrderedAnnulusAmbientSuccess
public import TFIMCKG.OrderedAnnulusMeasuredOrdering

/-! The contact clocks and the regular-label list are functions of
the actual ambient exterior profile. No fresh window variable is
read when constructing them. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedAnnulusDecodeProfile {E V : Type*} (s d : E → V) (R : V → Prop)
    (x : orderedAnnulusRegionalEdges s d R → Bool) (e : E) : Bool :=
  if h : R (s e) ∧ R (d e) then x ⟨e,h⟩ else false

theorem orderedAnnulusDecodeProfile_actual {E V : Type*} (s d : E → V) (R : V → Prop)
    (a : E → Bool) :
    orderedAnnulusDecodeProfile s d R (orderedAnnulusRegionalProfile s d R a) =
      orderedAnnulusRegionMask s d R a := by
  funext e
  by_cases h : R (s e) ∧ R (d e)
  · simp [orderedAnnulusDecodeProfile,orderedAnnulusRegionMask,orderedAnnulusRegionalProfile,h]
  · simp [orderedAnnulusDecodeProfile,orderedAnnulusRegionMask,h]

def orderedAnnulusAmbientClockVertex {N H cx cy j : ℕ} (M : ℕ)
    (F : OrderedAnnulusFit N H cx cy j) (p : ℕ) (t : Fin (M+1)) :
    OrderedAnnulusRectVertex N H M :=
  orderedAnnulusAmbientSites M F
    (orderedAnnulusFaceSite j (orderedAnnulusFaceIndex j p) (orderedAnnulusFaceOffset j p) 0,t)

def orderedAnnulusAmbientClockLabels {N H cx cy j M : ℕ} (F : OrderedAnnulusFit N H cx cy j)
    (a : OrderedAnnulusRectEdge N H M → Bool) :
    ℕ × Fin (M+1) → Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc)
      (graphFKDst orderedRectBondDst) a) :=
  fun z => Quotient.mk (fkClusterSetoid (graphFKSrc orderedRectBondSrc)
    (graphFKDst orderedRectBondDst) a) (orderedAnnulusAmbientClockVertex M F z.1 z.2)

def orderedAnnulusMeasuredList {L : Type*} (j M : ℕ)
    (label : ℕ × Fin (M+1) → L) (active : Finset L) (u : ℝ) : Finset (ℕ × L) :=
  ((Finset.range (8*j)).product active).filter fun z =>
    0 < orderedAnnulusFaceOffset j z.1 ∧ u ≤ orderedAnnulusClockVolume M label z.1 z.2

theorem orderedAnnulusMeasuredList_mem {L : Type*} (j M : ℕ)
    (label : ℕ × Fin (M+1) → L) (active : Finset L) (u : ℝ) (p : ℕ) (i : L) :
    (p,i) ∈ orderedAnnulusMeasuredList j M label active u ↔
      p < 8*j ∧ i ∈ active ∧ 0 < orderedAnnulusFaceOffset j p ∧
        u ≤ orderedAnnulusClockVolume M label p i := by
  unfold orderedAnnulusMeasuredList
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hp',hn,hv⟩
    obtain ⟨hp,hi⟩ := Finset.mem_product.mp hp'
    exact ⟨Finset.mem_range.mp hp,hi,hn,hv⟩
  · rintro ⟨hp,hi,hn,hv⟩
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp,hi⟩,hn,hv⟩

theorem orderedAnnulusMeasuredList_full {L : Type*} (j M : ℕ)
    (label : ℕ × Fin (M+1) → L) (active : Finset L) (u : ℝ) (p : ℕ) (i : L)
    (hp : p < 8*j) (hi : i ∈ active) (hNC : 0 < orderedAnnulusFaceOffset j p)
    (hu : u ≤ 1) (hF : ∀ t, label (p,t)=i) :
    (p,i) ∈ orderedAnnulusMeasuredList j M label active u := by
  apply (orderedAnnulusMeasuredList_mem j M label active u p i).mpr
  refine ⟨hp,hi,hNC,?_⟩
  rw [orderedAnnulusClockVolume_full M label p i hF]
  exact hu

theorem orderedAnnulusMeasuredList_nonregular {L : Type*} (j M : ℕ)
    (label : ℕ × Fin (M+1) → L) (active : Finset L) (u : ℝ) (p : ℕ) (i : L)
    (hp : p < 8*j) (hi : i ∈ active) (hNC : 0 < orderedAnnulusFaceOffset j p)
    (hNot : ¬ ∃ q, (q,i) ∈ orderedAnnulusMeasuredList j M label active u) :
    orderedAnnulusClockVolume M label p i < u := by
  by_contra hn
  exact hNot ⟨p,(orderedAnnulusMeasuredList_mem j M label active u p i).mpr
    ⟨hp,hi,hNC,le_of_not_gt hn⟩⟩

end TFIMCKG
