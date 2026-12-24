module
public import TFIMCKG.OrderedBornFourMass

/-! Algebra of measured band restrictions, abstract in both the site
carrier and the Hamiltonian. Its instantiation never compares inlined
physical spin sums by definitional equality. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Matrix

universe u v
variable {ι : Type u} {Block : Type v} [Fintype ι]

theorem orderedBornBandBadMass_restrict
    {Q : Matrix (SpinConfig ι) (SpinConfig ι) ℂ} (hQ : Q.IsHermitian)
    (blocks : Block→Finset ι) (A B : Set (Set Block)) (hAB : A⊆B) :
    orderedGibbsBadMass Q hQ (orderedBornBandSuccess blocks B)≤
      orderedGibbsBadMass Q hQ (orderedBornBandSuccess blocks A) := by
  apply orderedBornBadMass_antitone hQ
  rintro z ⟨P,hP,s,hs⟩
  exact ⟨P,hAB hP,s,hs⟩

theorem orderedBornBandBadMass_restrict_of_upper
    {Q : Matrix (SpinConfig ι) (SpinConfig ι) ℂ} (hQ : Q.IsHermitian)
    (blocks : Block→Finset ι) (A B : Set (Set Block)) (hAB : A⊆B)
    (δ : ℝ) (hδ : orderedGibbsBadMass Q hQ (orderedBornBandSuccess blocks A)≤δ) :
    orderedGibbsBadMass Q hQ (orderedBornBandSuccess blocks B)≤δ :=
  (orderedBornBandBadMass_restrict hQ blocks A B hAB).trans hδ

theorem ordered_real_upper_transfer {x y δ : ℝ} (h : x=y) (hδ : x≤δ) : y≤δ := h ▸ hδ

end TFIMCKG
