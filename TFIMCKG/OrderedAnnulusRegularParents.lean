module
public import TFIMCKG.OrderedAnnulusRadius

/-! The spanning forest of regular labels is constructed without
a graph-choice premise. A non-root label joins to the label just
before its first occurrence in the cyclically ordered contacts. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {L : Type*}

def orderedAnnulusRegularLabels (n : ℕ) (label : ℕ → L) : Finset L :=
  (Finset.range n).image label

def orderedAnnulusFirstIndices (n : ℕ) (label : ℕ → L) (x : L) : Finset ℕ :=
  (Finset.range n).filter fun i => label i=x

theorem orderedAnnulusFirstIndices_nonempty (n : ℕ) (label : ℕ → L) (x : L)
    (h : x ∈ orderedAnnulusRegularLabels n label) :
    (orderedAnnulusFirstIndices n label x).Nonempty := by
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩

def orderedAnnulusLabelRank (n : ℕ) (label : ℕ → L) (x : L) : ℕ :=
  if h : (orderedAnnulusFirstIndices n label x).Nonempty then
    (orderedAnnulusFirstIndices n label x).min' h else 0

theorem orderedAnnulusLabelRank_mem (n : ℕ) (label : ℕ → L) (x : L)
    (h : x ∈ orderedAnnulusRegularLabels n label) :
    orderedAnnulusLabelRank n label x < n ∧ label (orderedAnnulusLabelRank n label x)=x := by
  have hn := orderedAnnulusFirstIndices_nonempty n label x h
  unfold orderedAnnulusLabelRank
  rw [dif_pos hn]
  have hh := Finset.min'_mem (orderedAnnulusFirstIndices n label x) hn
  exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hh).1,(Finset.mem_filter.mp hh).2⟩

theorem orderedAnnulusLabelRank_le (n : ℕ) (label : ℕ → L) (i : ℕ) (hi : i<n) :
    orderedAnnulusLabelRank n label (label i) ≤ i := by
  have hm : i ∈ orderedAnnulusFirstIndices n label (label i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,rfl⟩
  have hn : (orderedAnnulusFirstIndices n label (label i)).Nonempty := ⟨i,hm⟩
  unfold orderedAnnulusLabelRank
  rw [dif_pos hn]
  exact Finset.min'_le _ _ hm

def orderedAnnulusRegularParent (n : ℕ) (label : ℕ → L) (x : L) : L :=
  label (orderedAnnulusLabelRank n label x-1)

/-- All children have an actual consecutive contact as parent,
and strict rank decrease gives the required deterministic forest. -/
theorem orderedAnnulusRegularParent_rank (n : ℕ) (label : ℕ → L) (x : L)
    (h : x ∈ orderedAnnulusRegularLabels n label) (hRoot : x ≠ label 0) :
    let i := orderedAnnulusLabelRank n label x
    let y := orderedAnnulusRegularParent n label x
    0 < i ∧ i < n ∧ label i=x ∧ label (i-1)=y ∧
      y ∈ orderedAnnulusRegularLabels n label ∧
      orderedAnnulusLabelRank n label y < i := by
  let i := orderedAnnulusLabelRank n label x
  have hi := orderedAnnulusLabelRank_mem n label x h
  have hPos : 0 < i := by
    by_contra hn
    have he : i=0 := by omega
    exact hRoot (hi.2.symm.trans (congrArg label he))
  have hi' : i-1 < n := by have hlt : i<n := hi.1; omega
  have hp : label (i-1) ∈ orderedAnnulusRegularLabels n label :=
    Finset.mem_image.mpr ⟨i-1,Finset.mem_range.mpr hi',rfl⟩
  refine ⟨hPos,hi.1,hi.2,rfl,hp,?_⟩
  have hR := orderedAnnulusLabelRank_le n label (i-1) hi'
  change orderedAnnulusLabelRank n label (label (i-1)) < i
  omega

end TFIMCKG
