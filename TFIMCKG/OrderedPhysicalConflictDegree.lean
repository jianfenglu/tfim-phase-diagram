module
public import TFIMCKG.OrderedPeierlsSelection
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Dist
public import Mathlib.Tactic.Ring

/-! Uniform comparison-box conflict degree by the actual lower/left
bond anchor and one orientation bit. The ambient comparison chart
is in lattice units, so the block scale cancels from the count. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {E : Type*} [Fintype E]

def orderedComparisonNeighborhood (anchor : E→(ℕ×ℕ)×Bool) (d : ℕ) (e : E) : Finset E :=
  Finset.univ.filter fun f => Nat.dist (anchor e).1.1 (anchor f).1.1≤d ∧
    Nat.dist (anchor e).1.2 (anchor f).1.2≤d

theorem orderedComparisonNeighborhood_self (anchor : E→(ℕ×ℕ)×Bool) (d : ℕ) :
    ∀ e,e∈orderedComparisonNeighborhood anchor d e := by
  intro e
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [Nat.dist]⟩

theorem orderedComparisonNeighborhood_symm (anchor : E→(ℕ×ℕ)×Bool) (d : ℕ) :
    ∀ e f,e∈orderedComparisonNeighborhood anchor d f↔f∈orderedComparisonNeighborhood anchor d e := by
  intro e f
  simp [orderedComparisonNeighborhood,Nat.dist_comm]

theorem orderedNatDist_box_code (a b d : ℕ) (h : Nat.dist a b≤d) :
    b+d-a<2*d+1 ∧ a≤b+d := by
  unfold Nat.dist at h
  omega

theorem orderedComparisonNeighborhood_card (anchor : E→(ℕ×ℕ)×Bool)
    (hInj : Function.Injective anchor) (d : ℕ) (e : E) :
    (orderedComparisonNeighborhood anchor d e).card≤2*(2*d+1)^2 := by
  classical
  let N := orderedComparisonNeighborhood anchor d e
  have hBounds (f : N) := (Finset.mem_filter.mp f.property).2
  let k (f : N) : (Fin (2*d+1)×Fin (2*d+1))×Bool :=
    ((⟨(anchor f.val).1.1+d-(anchor e).1.1,
       (orderedNatDist_box_code _ _ _ (hBounds f).1).1⟩,
      ⟨(anchor f.val).1.2+d-(anchor e).1.2,
       (orderedNatDist_box_code _ _ _ (hBounds f).2).1⟩),(anchor f.val).2)
  have hk : Function.Injective k := by
    intro f g he
    apply Subtype.ext
    apply hInj
    apply Prod.ext
    · apply Prod.ext
      · have h := congrArg (fun t : (Fin (2*d+1)×Fin (2*d+1))×Bool=>t.1.1.val) he
        change (anchor f.val).1.1+d-(anchor e).1.1=
          (anchor g.val).1.1+d-(anchor e).1.1 at h
        have hf := (orderedNatDist_box_code _ _ _ (hBounds f).1).2
        have hg := (orderedNatDist_box_code _ _ _ (hBounds g).1).2
        omega
      · have h := congrArg (fun t : (Fin (2*d+1)×Fin (2*d+1))×Bool=>t.1.2.val) he
        change (anchor f.val).1.2+d-(anchor e).1.2=
          (anchor g.val).1.2+d-(anchor e).1.2 at h
        have hf := (orderedNatDist_box_code _ _ _ (hBounds f).2).2
        have hg := (orderedNatDist_box_code _ _ _ (hBounds g).2).2
        omega
    · exact congrArg (fun t : (Fin (2*d+1)×Fin (2*d+1))×Bool=>t.2) he
  have hCard := Fintype.card_le_of_injective k hk
  simpa [N,Fintype.card_prod,pow_two, Nat.mul_comm _ 2] using hCard

/-- Inclusive rectangle covering a comparison region of half-width
A times a block, centered within two blocks of its lower/left anchor.
The extra one-block collar can be included in A. -/
def orderedComparisonEnvelope (o B A : ℕ) (a : ℕ×ℕ) : Set (ℕ×ℕ) :=
  {p | o+B*(a.1-A)≤p.1 ∧ p.1≤o+B*(a.1+A+2) ∧
       o+B*(a.2-A)≤p.2 ∧ p.2≤o+B*(a.2+A+2)}

theorem orderedComparisonEnvelope_overlap_coordinate (o B A x y p : ℕ) (hB : 0<B)
    (hx : o+B*(x-A)≤p ∧ p≤o+B*(x+A+2))
    (hy : o+B*(y-A)≤p ∧ p≤o+B*(y+A+2)) :
    Nat.dist x y≤2*A+2 := by
  have hxy0 : B*(x-A)≤B*(y+A+2) := by omega
  have hyx0 : B*(y-A)≤B*(x+A+2) := by omega
  have hxy : x-A≤y+A+2 := Nat.le_of_mul_le_mul_left hxy0 hB
  have hyx : y-A≤x+A+2 := Nat.le_of_mul_le_mul_left hyx0 hB
  unfold Nat.dist
  omega

theorem orderedComparisonEnvelope_disjoint_of_nonconflict
    (anchor : E→(ℕ×ℕ)×Bool) (o B A : ℕ) (hB : 0<B) {e f : E}
    (h : f∉orderedComparisonNeighborhood anchor (2*A+2) e) :
    Disjoint (orderedComparisonEnvelope o B A (anchor e).1)
      (orderedComparisonEnvelope o B A (anchor f).1) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  apply h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    orderedComparisonEnvelope_overlap_coordinate _ _ _ _ _ _ hB ⟨hp.1,hp.2.1⟩ ⟨hq.1,hq.2.1⟩,
    orderedComparisonEnvelope_overlap_coordinate _ _ _ _ _ _ hB hp.2.2 hq.2.2⟩

end TFIMCKG
