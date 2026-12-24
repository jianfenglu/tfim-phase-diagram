module
public import TFIMCKG.OrderedAnnulusPhysicalContraction
public import TFIMCKG.OrderedAnnulusRegularGap

/-! The exploration has exactly k-1 indexed tests, irrespective of
how many regular spatial contacts represent the same label. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {L : Type*}

def orderedAnnulusTestLabels (old regular : Finset L) (root : L) : Finset L :=
  (regular.erase root) ∪ (old \ regular)

theorem orderedAnnulusTestLabels_eq (old regular : Finset L) (root : L)
    (hSub : regular ⊆ old) (hRoot : root ∈ regular) :
    orderedAnnulusTestLabels old regular root = old.erase root := by
  ext x
  unfold orderedAnnulusTestLabels
  simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_sdiff]
  constructor
  · rintro (⟨hn,hr⟩|⟨ho,hn⟩)
    · exact ⟨hn,hSub hr⟩
    · exact ⟨fun h => hn (h.symm ▸ hRoot),ho⟩
  · rintro ⟨hn,ho⟩
    by_cases h : x∈regular
    · exact Or.inl ⟨hn,h⟩
    · exact Or.inr ⟨ho,h⟩

theorem orderedAnnulusTestLabels_card (old regular : Finset L) (root : L)
    (hSub : regular ⊆ old) (hRoot : root ∈ regular) :
    (orderedAnnulusTestLabels old regular root).card = old.card-1 := by
  rw [orderedAnnulusTestLabels_eq old regular root hSub hRoot]
  exact Finset.card_erase_of_mem (hSub hRoot)

/-- A regular label is reached by a real consecutive witness of
length at most twice the good window scale. The chart may have
multiple qualifying contacts at the same physical offset. -/
theorem orderedAnnulusRegularParent_short {W a n : ℕ} (label : ℕ → L)
    (x : L) (hx : x ∈ orderedAnnulusRegularLabels n label) (hRoot : x ≠ label 0)
    (p : ℕ → ℕ) (C : ℕ → Prop) (ha : 0 < a) (hW : a+1 ≤ W)
    (hGood : orderedAnnulusGoodFaceWindows W a C)
    (hMon : ∀ i < n, p (i-1) ≤ p i)
    (hConsecutive : ∀ i < n, 0 < i → ∀ q, p (i-1)<q → q<p i → ¬ C q) :
    let i := orderedAnnulusLabelRank n label x
    p i-p (i-1) ≤ 2*a := by
  let i := orderedAnnulusLabelRank n label x
  change p i-p (i-1) ≤ 2*a
  have hi := orderedAnnulusRegularParent_rank n label x hx hRoot
  by_cases hEq : p (i-1)=p i
  · rw [hEq,Nat.sub_self]
    exact Nat.zero_le _
  · have hm : p (i-1)≤p i := hMon i hi.2.1
    exact orderedAnnulusGoodFaceWindows_consecutive_gap ha hW hGood _ _
      (lt_of_le_of_ne hm hEq) (hConsecutive i hi.2.1 hi.1)

end TFIMCKG
