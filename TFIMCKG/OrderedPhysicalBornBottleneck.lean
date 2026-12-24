module
public import TFIMCKG.OrderedFullSquareWitness
public import TFIMCKG.OrderedPhysicalSlowdown

/-! Minimal bridge from the concrete four-band good-event mass
to the ordered physical Gaussian generator bottleneck witness.
The finite-Born tail estimate can be supplied independently. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Matrix

theorem orderedFullSquare_hasBallWitness_of_badMass {Block : Type*}
    (L : ℕ) (hL : 0<L) (b : Boundary) (K g p : ℝ)
    (blocks : Block→Finset (Site L)) (H V : Set (Set Block))
    (HB VB : Bool→Set (Set Block))
    (hH : ∀ j,HB j⊆H) (hV : ∀ j,VB j⊆V)
    (hI : ∀ P∈H,∀ Q∈V,∃ x,x∈P ∧ x∈Q)
    (hMh : ∀ i : Site L, ∃ j, ∀ P∈HB j,
      Disjoint P (orderedTouchedBlocks blocks (spinLightConeBall b i (L/1000))))
    (hMv : ∀ i : Site L, ∃ j, ∀ P∈VB j,
      Disjoint P (orderedTouchedBlocks blocks (spinLightConeBall b i (L/1000))))
    (hMass : orderedGibbsBadMass _ (hamiltonian_isHermitian L b K g)
      (orderedFourBandBornGood blocks HB VB)≤p) :
    HasOrderedBallWitness L b K g (L/1000) p := by
  unfold HasOrderedBallWitness
  refine ⟨orderedFourBandBornGood blocks HB VB,orderedFullSquareBornWitness blocks H V,?_,?_,?_,?_,hMass⟩
  · intro z
    exact orderedCrossingWitness_abs_le H V (orderedBlockSpinLabels blocks z)
  · let i : Site L := (⟨0,hL⟩,⟨0,hL⟩)
    exact (orderedFullSquareBornWitness_stable blocks H V HB VB (spinLightConeBall b i (L/1000))
      hH hV hI (hMh i) (hMv i)).2
  · exact orderedFullSquareBornWitness_centered L b K g blocks H V
  · intro i
    exact (orderedFullSquareBornWitness_stable blocks H V HB VB (spinLightConeBall b i (L/1000))
      hH hV hI (hMh i) (hMv i)).1

end TFIMCKG
