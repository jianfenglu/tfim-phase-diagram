module

public import TFIMCKG.NewResults.Glue.Road
public import TFIMCKG.NewResults.Wire.Tree
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Counting encounter boxes by boundary leaves

Appendix J.9.3, p. 140, L5389. In each component choose a root from its
reachable leaf labels. Associate to a connected box the labels it cuts
off from that root. The first box met on a path orders any two boxes
with overlapping label sets. Three separated leaves make the ordering
strict. This argument allows disconnected graphs and repeated labels
at a single boundary vertex.
-/

public section
namespace TFIMCKG.Wire
open Glue
open scoped Classical

variable {V E I L : Type} {s d : E → V} {U : E → Bool} {H : Set V}

/-- Of three mutually separated vertices, one is inaccessible from
both of the specified starting vertices. -/
private theorem misses_two (f : Fin 3 → V)
    (hsep : Pairwise fun k j => ¬ Via s d U H (f k) (f j)) (x y : V) :
    ∃ k, ¬ Via s d U H x (f k) ∧ ¬ Via s d U H y (f k) := by
  obtain ⟨i,j,hij,h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k => decide (Via s d U H x (f k))) (by simp)
  have he := decide_eq_decide.mp h
  by_cases hi : Via s d U H x (f i)
  · exact (hsep hij (hi.symm.trans (he.mp hi))).elim
  by_cases hy : Via s d U H y (f i)
  · exact ⟨j, mt he.mpr hi, fun hj => hsep hij (hy.symm.trans hj)⟩
  exact ⟨i,hi,hy⟩

/-- Follow the path to its first contact with either box, then travel
inside the box to its marked vertex. The other box is avoided throughout. -/
private theorem first_box {A B : Set V} {a b x : V} (hA : A ⊆ H) (hB : B ⊆ H)
    (hd : Disjoint A B) (ha : a ∈ A)
    (hca : ∀ u ∈ A, Via s d U A u a) (hcb : ∀ u ∈ B, Via s d U B u b)
    (hxA : x ∉ A) (hxB : x ∉ B) (h : Via s d U H x a) :
    Via s d U (H \ B) x a ∨ Via s d U (H \ A) x b := by
  obtain ⟨e,u,v,hp,he,hv,hit⟩ := h.first (H := (A ∪ B)ᶜ)
    (fun ht => ht.elim hxA hxB) (not_not.mpr (Or.inl ha))
  have before (C : Set V) (hs : C ⊆ A ∪ B) (hc : v ∉ C) : Via s d U (H \ C) x v := by
    have hu : Via s d U (H \ C) x u :=
      hp.mono fun _ ht => ⟨ht.1, fun hC => ht.2 (hs hC)⟩
    exact hu.trans (he.via hu.right ⟨hv,hc⟩)
  rcases not_not.mp hit with h₁ | h₂
  · have hvB := Set.disjoint_left.mp hd h₁
    exact Or.inl ((before B Set.subset_union_right hvB).trans
      ((hca v h₁).mono fun _ ht => ⟨hA ht, Set.disjoint_left.mp hd ht⟩))
  have hvA := Set.disjoint_left.mp hd.symm h₂
  exact Or.inr ((before A Set.subset_union_left hvA).trans
    ((hcb v h₂).mono fun _ ht => ⟨hB ht, Set.disjoint_left.mp hd.symm ht⟩))

/-- Suppose deleting any one of a family of disjoint connected boxes
separates three leaves reachable from that box. Then there are at most
twice as many boxes as leaf labels. Only the two label sets need to be finite. -/
theorem encounter_count [Fintype I] [Fintype L] (s d : E → V) (U : E → Bool) (H : Set V)
    (leaf : L → V) (D : I → Set V) (hsub : ∀ i, D i ⊆ H)
    (hdis : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hout : ∀ i l, leaf l ∉ D i)
    (hconn : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, Via s d U (D i) x y)
    (henc : ∀ i, ∃ a ∈ D i, ∃ f : Fin 3 → L,
      (∀ k, leaf (f k) ∉ D i ∧ Via s d U H a (leaf (f k))) ∧
      Pairwise (fun k j => ¬ Via s d U (H \ D i) (leaf (f k)) (leaf (f j)))) :
    Fintype.card I ≤ 2 * Fintype.card L := by
  choose a ha witness using henc
  choose f hf hsep using witness
  -- Choosing from the set of reachable labels makes the root independent
  -- of which marked box vertex represents a given component.
  let labels (i : I) : {T : Set L // T.Nonempty} :=
    ⟨{l | Via s d U H (a i) (leaf l)}, f i 0, (hf i 0).2⟩
  let pick (T : {T : Set L // T.Nonempty}) := T.2.some
  let root (i : I) := leaf (pick (labels i))
  have toRoot (i : I) : Via s d U H (a i) (root i) := (labels i).2.some_mem
  have sameRoot (i j : I) (h : Via s d U H (a i) (a j)) : root i = root j := by
    have he : labels i = labels j := by
      refine Subtype.ext (Set.ext fun l => ?_)
      exact ⟨fun hl => h.symm.trans hl, fun hl => h.trans hl⟩
    exact congrArg (fun T => leaf (pick T)) he
  let B (i : I) := Finset.univ.filter fun l : L =>
    Via s d U H (a i) (leaf l) ∧ ¬ Via s d U (H \ D i) (root i) (leaf l)
  have mem (i : I) (l : L) : l ∈ B i ↔
      Via s d U H (a i) (leaf l) ∧ ¬ Via s d U (H \ D i) (root i) (leaf l) := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
  have spare (i : I) (v : V) : ∃ l ∈ B i, ¬ Via s d U (H \ D i) v (leaf l) := by
    obtain ⟨k,hk,hv⟩ := misses_two (fun k => leaf (f i k)) (hsep i) (root i) v
    exact ⟨f i k, (mem i _).mpr ⟨(hf i k).2,hk⟩, hv⟩
  have eitherBox (i j : I) (hij : i ≠ j) (l : L) (h : Via s d U H (leaf l) (a i)) :
      Via s d U (H \ D j) (leaf l) (a i) ∨ Via s d U (H \ D i) (leaf l) (a j) :=
    first_box (hsub i) (hsub j) (hdis hij) (ha i)
      (fun u hu => hconn i u hu _ (ha i)) (fun u hu => hconn j u hu _ (ha j))
      (hout i l) (hout j l) h
  -- If i cuts the root off from j, every leaf cut off by j is cut
  -- off by i. The spare leaf at i witnesses strict inclusion.
  have nested (i j : I) (hij : i ≠ j) (hc : Via s d U H (a i) (a j))
      (h : ¬ Via s d U (H \ D i) (root i) (a j)) : B j ⊂ B i := by
    have hr := sameRoot i j hc
    have hi : Via s d U (H \ D j) (root i) (a i) :=
      (eitherBox i j hij (pick (labels i)) (toRoot i).symm).resolve_right h
    constructor
    · intro l hl
      obtain ⟨hv,hn⟩ := (mem j l).mp hl
      rw [← hr] at hn
      have hp := hc.trans hv
      refine (mem i l).mpr ⟨hp, fun hpath => ?_⟩
      rcases eitherBox i j hij l hp.symm with h₁ | h₂
      · exact hn (hi.trans h₁.symm)
      exact h (hpath.trans h₂)
    intro hrev
    obtain ⟨l,hl,hn⟩ := spare i (a j)
    have hp := ((mem i l).mp hl).1
    have h₁ := (eitherBox i j hij l hp.symm).resolve_right (fun h₂ => hn h₂.symm)
    have hblock := ((mem j l).mp (hrev hl)).2
    rw [← hr] at hblock
    exact hblock (hi.trans h₁.symm)
  refine card_le_twice_of_laminar B (fun i => ?_) (fun i j hij => ?_)
  · obtain ⟨l,hl,_⟩ := spare i (root i)
    exact ⟨l,hl⟩
  by_cases hd : Disjoint (B i) (B j)
  · exact Or.inl hd
  obtain ⟨l,hl,hk⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨hi,hni⟩ := (mem i l).mp hl
  obtain ⟨hj,hnj⟩ := (mem j l).mp hk
  have hc := hi.trans hj.symm
  right
  by_cases h : Via s d U (H \ D i) (root i) (a j)
  · left
    refine nested j i hij.symm hc.symm (fun h' => ?_)
    rcases eitherBox i j hij l hi.symm with h₁ | h₂
    · exact hnj (h'.trans h₁.symm)
    exact hni (h.trans h₂.symm)
  exact Or.inr (nested i j hij hc h)

end TFIMCKG.Wire
