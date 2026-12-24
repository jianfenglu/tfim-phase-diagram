module

public import TFIMCKG.NewResults.Walls.Strip

/-!
# A free overlap and the two components of a periodic overlap

For a split of a block of extent n, write q = ⌊n/4⌋. On a free axis
the overlap has width n−2q. On a periodic axis its two components
have widths q and n−3q, with reversed boundary roles on the second.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L n w h : ℕ} {b c d : Boundary}

theorem BlockAxis.card_overlap (A : BlockAxis L b n c) (B : BlockAxis L b h d) (turn : Bool) :
    (A.overlap B turn).card = (n - 2 * (n/4)) * h := by
  rw [overlap, Finset.card_sdiff_of_subset
    (Finset.union_subset (blockRectangle_mono turn (A.core_subset false))
      (blockRectangle_mono turn (A.core_subset true))),
    Finset.card_union_of_disjoint (A.rectangle_disjoint B turn),
    blockRectangle_card,blockRectangle_card,blockRectangle_card,
    A.card_full,B.card_full,A.card_core,A.card_core,Nat.sub_mul,← add_mul,two_mul]

namespace WallBand
variable (A : BlockAxis L b n c) (B : BlockAxis L b h d) (turn : Bool)

theorem subset_overlap (R : WallBand n c w) {rev : Bool} (hr : R.Spans rev) :
    Finset.univ.map (R.chart A B turn) ⊆ A.overlap B turn := by
  intro x hx
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_map.mp hx
  exact (A.point_overlap B turn (R.posEmb i,j)).mpr (hr.interior i)

/-- Interior between the two end cores on a free axis. -/
def middle (hn : 4 ≤ n) : WallBand n .free (n - 2 * (n/4)) :=
  ⟨n/4, by omega, by omega, by omega, by omega, by omega⟩

/-- First interval, with the first core on the left. -/
def near (hn : 4 ≤ n) : WallBand n .periodic (n/4) :=
  ⟨n/4, by omega, by omega, by omega, by omega, by simp⟩

/-- Second interval, ending at the periodic seam. -/
def far (hn : 4 ≤ n) : WallBand n .periodic (n - 3 * (n/4)) :=
  ⟨3 * (n/4), by omega, by omega, by omega, by omega, by simp⟩

variable (hn : 4 ≤ n)

theorem spans_middle : (middle hn).Spans false := by
  constructor
  · intro i
    simp only [posEmb_val,middle,blockAxisCore,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  · simp [left,middle,blockAxisCore]; omega
  · simp [right,middle,blockAxisCore,show n/4 + (n - 2 * (n/4)) ≠ n by omega]; omega

theorem spans_near : (near hn).Spans false := by
  constructor
  · intro i
    simp only [posEmb_val,near,blockAxisCore,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  · simp [left,near,blockAxisCore]; omega
  · simp [right,near,blockAxisCore,show n/4 + n/4 ≠ n by omega]; omega

theorem spans_far : (far hn).Spans true := by
  constructor
  · intro i
    simp only [posEmb_val,far,blockAxisCore,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  · simp [left,far,blockAxisCore]; omega
  · simp [right,far,blockAxisCore,show 3*(n/4) + (n - 3*(n/4)) = n by omega]; omega

theorem middle_cover (X : BlockAxis L b n .free) :
    Finset.univ.map ((middle hn).chart X B turn) = X.overlap B turn := by
  refine Finset.eq_of_subset_of_card_le
    (subset_overlap X B turn _ (spans_middle hn)) ?_
  simp [BlockAxis.card_overlap]

theorem periodic_ne (X : BlockAxis L b n .periodic)
    (x : Fin (n/4) × Fin h) (y : Fin (n - 3 * (n/4)) × Fin h) :
    (near hn).chart X B turn x ≠ (far hn).chart X B turn y := by
  intro he
  have he' := (X.point B turn).injective he
  have hi : (near hn).posEmb x.1 = (far hn).posEmb y.1 := congrArg Prod.fst he'
  simp only [Fin.ext_iff,posEmb_val,near,far] at hi
  omega

theorem periodic_disjoint (X : BlockAxis L b n .periodic) :
    Disjoint (Finset.univ.map ((near hn).chart X B turn))
      (Finset.univ.map ((far hn).chart X B turn)) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨y,_,he⟩ := Finset.mem_map.mp hj
  exact periodic_ne B turn hn X x y he.symm

theorem periodic_cover (X : BlockAxis L b n .periodic) :
    Finset.univ.map ((near hn).chart X B turn) ∪
      Finset.univ.map ((far hn).chart X B turn) = X.overlap B turn := by
  refine Finset.eq_of_subset_of_card_le (Finset.union_subset
    (subset_overlap X B turn _ (spans_near hn)) (subset_overlap X B turn _ (spans_far hn))) ?_
  rw [Finset.card_union_of_disjoint (periodic_disjoint B turn hn X)]
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    BlockAxis.card_overlap,← add_mul]
  exact Nat.mul_le_mul_right h (by omega)

end WallBand

end TFIMCKG
