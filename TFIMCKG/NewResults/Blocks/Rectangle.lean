module

public import TFIMCKG.NewResults.Blocks.Axis
public import TFIMCKG.NewResults.Blocks.Depth
public import TFIMCKG.NewResults.Walls.Grid

/-!
# Induced rectangles and cylindrical cuts

Appendix K.4.2, L5672–5674. In either direction each core takes
a quarter of the long axis, rounded down. The two children lose
at least one eighth of the sites at every nonterminal node. The
newly cut axis has free ends, including after a cut of a circle.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L n h M : ℕ} {b c d : Boundary} {K g C : ℝ}

/-- The first axis is the one being split. -/
def blockRectangle (turn : Bool) (X Y : Finset (Fin L)) : Finset (Site L) :=
  if turn then Y ×ˢ X else X ×ˢ Y

theorem blockRectangle_card (turn : Bool) (X Y : Finset (Fin L)) :
    (blockRectangle turn X Y).card = X.card * Y.card := by
  cases turn <;> simp [blockRectangle,mul_comm]

theorem blockRectangle_mono (turn : Bool) {X X' Y : Finset (Fin L)}
    (hX : X ⊆ X') : blockRectangle turn X Y ⊆ blockRectangle turn X' Y := by
  cases turn
  · exact Finset.product_subset_product_left hX
  · exact Finset.product_subset_product_right hX

theorem blockRectangle_sdiff (turn : Bool) (X X' Y : Finset (Fin L)) :
    blockRectangle turn X Y \ blockRectangle turn X' Y =
      blockRectangle turn (X \ X') Y := by
  ext ⟨i,j⟩
  cases turn <;> simp [blockRectangle] <;> tauto

/-- All nonterminal members are products of two induced axes. -/
def IsRodRectangle (b : Boundary) (S : Finset (Site L)) : Prop :=
  S.card ≤ 9 ∨ ∃ (n h : ℕ) (c d : Boundary) (A : BlockAxis L b n c) (B : BlockAxis L b h d),
    3 ≤ n ∧ 3 ≤ h ∧ S = A.full ×ˢ B.full

theorem isRodRectangle_univ (L : ℕ) (b : Boundary) :
    IsRodRectangle b (Finset.univ : Finset (Site L)) := by
  rcases lt_or_ge L 3 with h | h
  · left
    rw [Finset.card_univ,card_site]
    exact (Nat.pow_le_pow_left h.le 2)
  · right
    exact ⟨L,L,b,b,BlockAxis.id L b,BlockAxis.id L b,h,h,by simp⟩

namespace BlockAxis

variable (A : BlockAxis L b n c) (B : BlockAxis L b h d) (turn : Bool)

theorem rectangle_disjoint :
    Disjoint (blockRectangle turn (A.core false) B.full)
      (blockRectangle turn (A.core true) B.full) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  cases turn
  · exact Finset.disjoint_left.mp A.disjoint_core (Finset.mem_product.mp hi).1
      (Finset.mem_product.mp hj).1
  · exact Finset.disjoint_left.mp A.disjoint_core (Finset.mem_product.mp hi).2
      (Finset.mem_product.mp hj).2

theorem rectangle_separated (hn : 4 ≤ n) :
    ∀ i ∈ blockRectangle turn (A.core false) B.full,
    ∀ j ∈ blockRectangle turn (A.core true) B.full, adjacent b i j = false := by
  intro i hi j hj
  cases turn
  · have hu := (Finset.mem_product.mp hi).1
    have hv := (Finset.mem_product.mp hj).1
    have he : i.1 ≠ j.1 := fun h => Finset.disjoint_left.mp A.disjoint_core hu (h.symm ▸ hv)
    simp [adjacent,he,A.coordinateNeighbor_core_eq_false hn hu hv]
  · have hu := (Finset.mem_product.mp hi).2
    have hv := (Finset.mem_product.mp hj).2
    have he : i.2 ≠ j.2 := fun h => Finset.disjoint_left.mp A.disjoint_core hu (h.symm ▸ hv)
    simp [adjacent,he,A.coordinateNeighbor_core_eq_false hn hu hv]

theorem rectangle_child (hn : 4 ≤ n) (hh : 3 ≤ h) (side : Bool) :
    IsRodRectangle b
      (blockRectangle turn A.full B.full \ blockRectangle turn (A.core side) B.full) := by
  rw [blockRectangle_sdiff]
  obtain ⟨A',he⟩ := A.child hn side
  rw [← he]
  right
  cases turn
  · exact ⟨_,_,_,_,A',B,by omega,hh,rfl⟩
  · exact ⟨_,_,_,_,B,A',hh,by omega,rfl⟩

theorem rectangle_shrink (hn : 4 ≤ n) (side : Bool) :
    8 * (blockRectangle turn A.full B.full \ blockRectangle turn (A.core side) B.full).card ≤
      7 * (blockRectangle turn A.full B.full).card := by
  rw [blockRectangle_sdiff, blockRectangle_card, blockRectangle_card,
    Finset.card_sdiff_of_subset (A.core_subset side), A.card_full, A.card_core,
    ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end BlockAxis

/-- The only wall estimates used by the recurrence are cuts along a
longer axis of an induced rectangle, at a single resolution. -/
def RodRectangleWalls (L : ℕ) (b : Boundary) (K g : ℝ) (M : ℕ) (C : ℝ) : Prop :=
  ∀ {n h : ℕ} {c d : Boundary} (A : BlockAxis L b n c) (B : BlockAxis L b h d)
    (turn : Bool), 4 ≤ n → 3 ≤ h → h ≤ n →
    rodGridWall b K g M (blockRectangle turn A.full B.full)
      (blockRectangle turn (A.core false) B.full) (blockRectangle turn (A.core true) B.full) ≤ C

private theorem rodRectangle_split (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (hK : 0 ≤ K) (hg : 0 < g) (H : RodRectangleWalls L b K g M C)
    (A : BlockAxis L b n c) (B : BlockAxis L b h d) (turn : Bool)
    (hn : 4 ≤ n) (hh : 3 ≤ h) (hle : h ≤ n) :
    let S := blockRectangle turn A.full B.full
    ∃ U V : Finset (Site L), U ⊆ S ∧ V ⊆ S ∧ IsRodRectangle b (S \ U) ∧
      IsRodRectangle b (S \ V) ∧ 8 * (S \ U).card ≤ 7 * S.card ∧
      8 * (S \ V).card ≤ 7 * S.card ∧
      BlockCross (rodGridWeight L b K g M) S U V (Real.exp (2*C)) := by
  intro S
  exact ⟨_, _, blockRectangle_mono turn (A.core_subset false),
    blockRectangle_mono turn (A.core_subset true),
    A.rectangle_child B turn hn hh false, A.rectangle_child B turn hn hh true,
    A.rectangle_shrink B turn hn false, A.rectangle_shrink B turn hn true,
    rodGridWeight_cross hDSS hK hg (blockRectangle_mono turn (A.core_subset false))
      (A.rectangle_disjoint B turn) (A.rectangle_separated B turn hn)
      (H A B turn hn hh hle)⟩

theorem RodRectangleWalls.recursion (H : RodRectangleWalls L b K g M C)
    (hDSS : DisorderedStandardFiniteDSSSingleSite) (hK : 0 ≤ K) (hg : 0 < g) :
    BlockRecursion (rodGridWeight L b K g M) (IsRodRectangle b) (Real.exp (2*C)) := by
  rintro S (hs | ⟨n,h,c,d,A,B,hn,hh,rfl⟩) hS
  · exact False.elim ((not_lt_of_ge hs) hS)
  rw [Finset.card_product,A.card_full,B.card_full] at hS
  have he : 4 ≤ n ∨ 4 ≤ h := by
    by_contra! hlt
    exact (not_le.mpr hS) (Nat.mul_le_mul (show n ≤ 3 by omega) (show h ≤ 3 by omega))
  rcases le_total h n with hle | hle
  · exact rodRectangle_split hDSS hK hg H A B false (by omega) hh hle
  · exact rodRectangle_split hDSS hK hg H B A true (by omega) hn hle

open Filter in
/-- Appendix K.4 from neutral wall estimates. Choose C before the
volume. The acceptable resolutions may depend on the volume. -/
theorem rod_polynomial_gap_of_rectangle_walls_of_inputs
    (hDSS : DisorderedStandardFiniteDSSSingleSite) (hK : 0 ≤ K) (hg : 0 < g)
    (hw : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      ∃ᶠ t in atTop, RodRectangleWalls L b K g (rodGridIndex t) C) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg := by
  obtain ⟨C,hC,H⟩ := hw
  exact rod_polynomial_gap_of_block_recursion_of_inputs hK hg
    (Real.one_le_exp (by positivity : 0 ≤ 2*C)) (fun L b hb => (H L b hb).mono
      fun n hn => ⟨_,isRodRectangle_univ L b,hn.recursion hDSS hK hg⟩)

end TFIMCKG
