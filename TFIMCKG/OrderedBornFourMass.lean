module
public import TFIMCKG.OrderedFullSquareWitness
public import TFIMCKG.OrderedFiniteContourPeierls

/-! Add four per-band finite-volume tail bounds using the actual Born mass.
The signed crossing intersection is supplied separately by planar geometry. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators Matrix ComplexOrder

def orderedBornBandSuccess {Block ι : Type*} (blocks : Block → Finset ι)
    (paths : Set (Set Block)) : Set (SpinConfig ι) :=
  {z | ∃ P ∈ paths, ∃ s, monochromaticPath (orderedBlockSpinLabels blocks z) P s}

section Mass
variable {ι : Type*} [Fintype ι]
variable {Q : Matrix (SpinConfig ι) (SpinConfig ι) ℂ} (hQ : Q.IsHermitian)

theorem orderedBornBadMass_antitone {A B : Set (SpinConfig ι)} (hAB : A⊆B) :
    orderedGibbsBadMass Q hQ B ≤ orderedGibbsBadMass Q hQ A := by
  unfold orderedGibbsBadMass
  apply Finset.sum_le_sum
  intro z _
  by_cases a : z∈A
  · have b : z∈B := hAB a
    simp [a,b]
  · by_cases b : z∈B <;> simp [a,b,orderedGibbsMass_nonneg hQ z]

theorem orderedBornBadMass_inter_le (A B : Set (SpinConfig ι)) :
    orderedGibbsBadMass Q hQ (A∩B) ≤ orderedGibbsBadMass Q hQ A+orderedGibbsBadMass Q hQ B := by
  unfold orderedGibbsBadMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  by_cases a : z∈A <;> by_cases b : z∈B <;> simp [a,b,orderedGibbsMass_nonneg hQ z]

theorem orderedBornBadMass_four_le (A₀ A₁ B₀ B₁ G : Set (SpinConfig ι)) (δ : ℝ)
    (hG : (A₀∩A₁)∩(B₀∩B₁)⊆G)
    (hA₀ : orderedGibbsBadMass Q hQ A₀≤δ) (hA₁ : orderedGibbsBadMass Q hQ A₁≤δ)
    (hB₀ : orderedGibbsBadMass Q hQ B₀≤δ) (hB₁ : orderedGibbsBadMass Q hQ B₁≤δ) :
    orderedGibbsBadMass Q hQ G≤4*δ := by
  let mass := orderedGibbsBadMass Q hQ
  have hA : mass (A₀∩A₁)≤δ+δ :=
    (orderedBornBadMass_inter_le hQ A₀ A₁).trans (add_le_add hA₀ hA₁)
  have hB : mass (B₀∩B₁)≤δ+δ :=
    (orderedBornBadMass_inter_le hQ B₀ B₁).trans (add_le_add hB₀ hB₁)
  calc
    _ ≤ mass ((A₀∩A₁)∩(B₀∩B₁)) := orderedBornBadMass_antitone hQ hG
    _ ≤ mass (A₀∩A₁)+mass (B₀∩B₁) := orderedBornBadMass_inter_le hQ _ _
    _ ≤ (δ+δ)+(δ+δ) := add_le_add hA hB
    _ = 4*δ := by ring

end Mass

theorem orderedBornFourBandBadMass {Block ι : Type*} [Fintype ι]
    {Q : Matrix (SpinConfig ι) (SpinConfig ι) ℂ} (hQ : Q.IsHermitian)
    (blocks : Block→Finset ι) (H V : Set (Set Block)) (HB VB : Bool→Set (Set Block))
    (hH : ∀ j,HB j⊆H) (hV : ∀ j,VB j⊆V)
    (hI : ∀ P∈H,∀ R∈V,∃ x,x∈P∧x∈R) (δ : ℝ)
    (hHB : ∀ j,orderedGibbsBadMass Q hQ (orderedBornBandSuccess blocks (HB j))≤δ)
    (hVB : ∀ j,orderedGibbsBadMass Q hQ (orderedBornBandSuccess blocks (VB j))≤δ) :
    orderedGibbsBadMass Q hQ (orderedFourBandBornGood blocks HB VB)≤4*δ := by
  refine orderedBornBadMass_four_le hQ _ _ _ _ _ δ ?_ (hHB false) (hHB true) (hVB false) (hVB true)
  intro z hz
  apply orderedFourBandGood_of_individual (orderedBlockSpinLabels blocks z) H V HB VB hH hV hI
  · intro j
    cases j
    · exact hz.1.1
    · exact hz.1.2
  · intro j
    cases j
    · exact hz.2.1
    · exact hz.2.2

end TFIMCKG
