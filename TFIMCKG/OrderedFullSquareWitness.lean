module
public import TFIMCKG.OrderedBandWitness

/-! The literal source observable takes crossings of the entire measured
square. Four bands are used only to certify its stability, not to
restrict the definition on configurations outside the good event. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {Block ι : Type*}

def orderedFullSquareBornWitness (blocks : Block → Finset ι)
    (H V : Set (Set Block)) (z : SpinConfig ι) : ℝ :=
  orderedCrossingWitness H V (orderedBlockSpinLabels blocks z)

/-- Four surviving band paths of one sign give the value of the
entire-square witness even after an arbitrary local spin change.
The changed configuration need not belong to the good event. -/
theorem orderedFullSquareBornWitness_stable (blocks : Block → Finset ι)
    (H V : Set (Set Block)) (HBand VBand : Bool → Set (Set Block)) (R : Set ι)
    (hHFull : ∀ j, HBand j ⊆ H) (hVFull : ∀ j, VBand j ⊆ V)
    (hIntersect : ∀ P ∈ H, ∀ Q ∈ V, ∃ x, x ∈ P ∧ x ∈ Q)
    (hH : ∃ j, ∀ P ∈ HBand j, Disjoint P (orderedTouchedBlocks blocks R))
    (hV : ∃ j, ∀ P ∈ VBand j, Disjoint P (orderedTouchedBlocks blocks R)) :
    stableOffRegion R (orderedFourBandBornGood blocks HBand VBand)
      (orderedFullSquareBornWitness blocks H V) ∧
    (∀ z ∈ orderedFourBandBornGood blocks HBand VBand,
      |orderedFullSquareBornWitness blocks H V z| = 1) := by
  have h (z w : SpinConfig ι) (hz : z ∈ orderedFourBandBornGood blocks HBand VBand)
      (hw : agreeOffRegion R z w) :
      |orderedFullSquareBornWitness blocks H V z| = 1 ∧
      orderedFullSquareBornWitness blocks H V z = orderedFullSquareBornWitness blocks H V w := by
    obtain ⟨s,hh,hv⟩ := (show orderedFourBandGood HBand VBand (orderedBlockSpinLabels blocks z) from hz)
    obtain ⟨j,hj⟩ := hH
    obtain ⟨k,hk⟩ := hV
    obtain ⟨P,hP,hps⟩ := hh j
    obtain ⟨Q,hQ,hqs⟩ := hv k
    have hSame (x : Block) (hx : x ∉ orderedTouchedBlocks blocks R) :
        orderedBlockSpinLabels blocks w x = orderedBlockSpinLabels blocks z x := by
      have he : orderedBlockMagnetization blocks w x = orderedBlockMagnetization blocks z x := by
        unfold orderedBlockMagnetization
        apply Finset.sum_congr rfl
        intro y hy
        rw [hw y (fun hR => hx ⟨y,hy,hR⟩)]
      unfold orderedBlockSpinLabels
      rw [he]
    have hKeep (T : Set Block) (hT : Disjoint T (orderedTouchedBlocks blocks R))
        (hMon : monochromaticPath (orderedBlockSpinLabels blocks z) T s) :
        monochromaticPath (orderedBlockSpinLabels blocks w) T s := by
      intro x hx
      rw [hSame x (fun hR => Set.disjoint_left.mp hT hx hR)]
      exact hMon x hx
    have hez : orderedTwoOrientationSign H V (orderedBlockSpinLabels blocks z) s :=
      ⟨⟨P,hHFull j hP,hps⟩,⟨Q,hVFull k hQ,hqs⟩⟩
    have hew : orderedTwoOrientationSign H V (orderedBlockSpinLabels blocks w) s :=
      ⟨⟨P,hHFull j hP,hKeep P (hj P hP) hps⟩,⟨Q,hVFull k hQ,hKeep Q (hk Q hQ) hqs⟩⟩
    unfold orderedFullSquareBornWitness
    rw [orderedCrossingWitness_eq_spin _ _ hIntersect _ hez,orderedCrossingWitness_eq_spin _ _ hIntersect _ hew]
    exact ⟨by cases s <;> norm_num [spin],rfl⟩
  exact ⟨fun z hz w hw => (h z w hz hw).2,fun z hz => (h z z hz (fun _ _ => rfl)).1⟩

/-- The literal full-square witness remains spin-flip odd and exactly
centered for the physical TFIM Gibbs Born distribution. -/
theorem orderedFullSquareBornWitness_centered (L : ℕ) (b : Boundary) (K g : ℝ)
    (blocks : Block → Finset (Site L)) (H V : Set (Set Block)) :
    (gibbsState (hamiltonian L b K g) (hamiltonian_isHermitian L b K g) *
      Matrix.diagonal (fun z => (orderedFullSquareBornWitness blocks H V z : ℂ))).trace = 0 := by
  simpa [orderedFullSquareBornWitness,orderedFourBandBornWitness,orderedUnionBands]
    using orderedFourBandBornWitness_centered L b K g blocks (fun _ => H) (fun _ => V)

/-- Simultaneous unsigned open crossings in the bands are enough.
Planar intersections force their signs to agree; no extra sign
probability estimate is added. -/
theorem orderedFourBandGood_of_individual (labels : OrderedBlockLabels Block)
    (H V : Set (Set Block)) (HBand VBand : Bool → Set (Set Block))
    (hHFull : ∀ j, HBand j ⊆ H) (hVFull : ∀ j, VBand j ⊆ V)
    (hIntersect : ∀ P ∈ H, ∀ Q ∈ V, ∃ x, x ∈ P ∧ x ∈ Q)
    (hH : ∀ j, ∃ P ∈ HBand j, ∃ s, monochromaticPath labels P s)
    (hV : ∀ j, ∃ P ∈ VBand j, ∃ s, monochromaticPath labels P s) :
    orderedFourBandGood HBand VBand labels := by
  obtain ⟨P₀,hP₀,s,hPs⟩ := hH false
  obtain ⟨Q₀,hQ₀,t,hQt⟩ := hV false
  have same (P : Set Block) (hP : P ∈ H) (Q : Set Block) (hQ : Q ∈ V)
      (s t : Bool) (hs : monochromaticPath labels P s) (ht : monochromaticPath labels Q t) :
      s = t := by
    obtain ⟨x,hx,hy⟩ := hIntersect P hP Q hQ
    exact Option.some.inj ((hs x hx).symm.trans (ht x hy))
  have hst := same P₀ (hHFull false hP₀) Q₀ (hVFull false hQ₀) s t hPs hQt
  refine ⟨s,?_,?_⟩
  · intro j
    obtain ⟨P,hP,u,hu⟩ := hH j
    have he := same P (hHFull j hP) Q₀ (hVFull false hQ₀) u t hu hQt
    exact ⟨P,hP,(he.trans hst.symm) ▸ hu⟩
  · intro j
    obtain ⟨Q,hQ,u,hu⟩ := hV j
    have he := same P₀ (hHFull false hP₀) Q (hVFull j hQ) s u hPs hu
    exact ⟨Q,hQ,he.symm ▸ hu⟩

/-- A walk with genuine matching nonzero labels preserves the
starting block label; hence its support is monochromatic. -/
theorem orderedOpenBlockConnected_label (labels : OrderedBlockLabels Block)
    (adj : Block → Block → Prop) {x y : Block}
    (h : Relation.EqvGen (fun a b => adj a b ∧
      ∃ s : Bool, labels a = some s ∧ labels b = some s) x y) :
    labels x = labels y := by
  induction h with
  | refl => rfl
  | rel a b h =>
    obtain ⟨_,s,ha,hb⟩ := h
    exact ha.trans hb.symm
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem orderedOpenBlockSupport_monochromatic (labels : OrderedBlockLabels Block)
    (adj : Block → Block → Prop) (S : Set Block) (x : Block) (s : Bool)
    (hx : labels x = some s)
    (h : ∀ y ∈ S, Relation.EqvGen (fun a b => adj a b ∧
      ∃ t : Bool, labels a = some t ∧ labels b = some t) x y) :
    monochromaticPath labels S s := fun y hy =>
  (orderedOpenBlockConnected_label labels adj (h y hy)).symm.trans hx

end TFIMCKG
