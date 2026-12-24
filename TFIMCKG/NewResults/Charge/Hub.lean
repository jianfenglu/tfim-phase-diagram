module

public import TFIMCKG.NewResults.Charge.Counts
public import TFIMCKG.NewResults.Currents.PairContact

/-!
# Joining the charged components of two parity graphs

Appendix I.6.1, p. 115, L4751–4755. Expand the determinant of the
total winding vectors to select two components of different nonzero
types. A charged component meets at least one of these two hubs. One
rod joins the hubs, and one per charged component suffices for the rest.
-/

public section
namespace TFIMCKG
open scoped Classical

/-- A nonzero determinant of the total charges witnesses a pair of
components with different nonzero winding vectors. -/
private theorem component_hubs {I J : Type} [Fintype I] [Fintype J]
    (a : I → ZMod 2 × ZMod 2) (b : J → ZMod 2 × ZMod 2)
    (ha : (∑ i, (a i).1) = 1 ∧ (∑ i, (a i).2) = 0)
    (hb : (∑ j, (b j).1) = 1 ∧ (∑ j, (b j).2) = 1) :
    ∃ i j, a i ≠ (0, 0) ∧ b j ≠ (0, 0) ∧ a i ≠ b j := by
  have h : (∑ i, ∑ j, ((a i).1 * (b j).2 + (a i).2 * (b j).1)) ≠ 0 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ha.1, ha.2, hb.1, hb.2, one_mul, zero_mul, add_zero]
    exact one_ne_zero
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have det : ∀ x y z t : ZMod 2, x * t + y * z ≠ 0 →
      (x, y) ≠ (0, 0) ∧ (z, t) ≠ (0, 0) ∧ (x, y) ≠ (z, t) := by decide
  exact ⟨i, j, det _ _ _ _ hj⟩

/-- Join two hubs by one rod. Each marked component has a type different
from at least one hub and needs at most one more rod. -/
private theorem join_hubs {I R U : Type} [Fintype U] [DecidableEq R]
    (u : I → ZMod 2 × ZMod 2) (visits : I → R → Prop) (g : U → I)
    (hg : ∀ j, u (g j) ≠ (0, 0))
    (a b : I) (ha : u a ≠ (0, 0)) (hb : u b ≠ (0, 0)) (hab : u a ≠ u b)
    (hc : ∀ i j, u i ≠ (0, 0) → u j ≠ (0, 0) → u i ≠ u j →
      ∃ r, visits i r ∧ visits j r) :
    ∃ S : Finset R, S.card ≤ Fintype.card U + 1 ∧
      ∀ z : I → Bool, (∀ i j r, r ∈ S → visits i r → visits j r → z i = z j) →
        ∃ c, ∀ j, z (g j) = c := by
  obtain ⟨r, hr, hs⟩ := hc a b ha hb hab
  have touch (j : U) : ∃ t, visits (g j) t ∧ (visits a t ∨ visits b t) := by
    by_cases h : u (g j) = u a
    · obtain ⟨t, ht, he⟩ := hc (g j) b (hg j) hb (h ▸ hab)
      exact ⟨t, ht, Or.inr he⟩
    · obtain ⟨t, ht, he⟩ := hc (g j) a (hg j) ha h
      exact ⟨t, ht, Or.inl he⟩
  choose f hf hf' using touch
  let S := insert r (Finset.univ.image f)
  refine ⟨S, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _), ?_⟩
  · exact Finset.card_image_le
  intro z hz
  have he : z a = z b := hz a b r (Finset.mem_insert_self _ _) hr hs
  refine ⟨z a, fun j => ?_⟩
  have hm : f j ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ j))
  rcases hf' j with h | h
  · exact hz _ _ _ hm (hf j) h
  · exact (hz _ _ _ hm (hf j) h).trans he.symm

private theorem color_charge_eq {V E : Type} [Fintype V] [Fintype E]
    (s d : E → V) (A p : E → Bool) (c : V → Bool) (hc : fkColorCompatible s d A c)
    (z : Bool) (h : ∀ i, partCharge s d A p i ≠ 0 → fkClusterColorEquiv s d A ⟨c, hc⟩ i = z) :
    (∑ e, binaryBit (A e) * binaryBit (p e) * binaryBit (c (s e))) =
      seamCharge A p * binaryBit z := by
  rw [← partCharge_total s d A p, Finset.sum_mul]
  refine (partCharge_sum s d A p (binaryBit ∘ fkClusterColorEquiv s d A ⟨c, hc⟩)).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : partCharge s d A p i = 0
  · rw [hi, zero_mul, zero_mul]
  · rw [Function.comp_apply, h i hi]

namespace SpatialGrid

/-- Select the rods from the two parity graphs before observing the
reserve. Opening all vertical bonds there forces component neutrality. -/
theorem Periods.hub_rods {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    {M : ℕ} {G : SpatialGrid R} {p q : R ⊕ R → Bool} (hp : G.Periods p q)
    (A B : GraphFKEdge R (R ⊕ R) M → Bool)
    (hA : binaryIncidence (graphFKSrc src) (graphFKDst G.dst) (binaryBit ∘ A) = 0)
    (hB : binaryIncidence (graphFKSrc src) (graphFKDst G.dst) (binaryBit ∘ B) = 0)
    (ha : seamCharge A (spatialSeam p) = 1 ∧ seamCharge A (spatialSeam q) = 0)
    (hb : seamCharge B (spatialSeam p) = 1 ∧ seamCharge B (spatialSeam q) = 1)
    {k : ℕ}
    (hc : chargedCount (graphFKSrc src) (graphFKDst G.dst) A (spatialSeam p) ≤ k)
    (hd : chargedCount (graphFKSrc src) (graphFKDst G.dst) B (spatialSeam p) ≤ k) :
    ∃ S : Finset R, S.card ≤ 2*k + 1 ∧ ∀ ω, allVertical S ω →
      supportNeutral (graphFKSrc src) (graphFKDst G.dst) (exteriorSpinXor A B)
        (A ⊔ B ⊔ ω) (spatialSeam p) := by
  let s := graphFKSrc (M := M) (src (R := R))
  let d := graphFKDst (M := M) G.dst
  let I := OddPart s d
  let u (C : GraphFKEdge R (R ⊕ R) M → Bool) (i : I C) :=
    (partCharge s d C (spatialSeam p) i, partCharge s d C (spatialSeam q) i)
  let visits (C : GraphFKEdge R (R ⊕ R) M → Bool) (i : I C) (r : R) :=
    ∃ t, oddPart s d C (r, t) = i
  obtain ⟨a, b, ha', hb', hab⟩ := component_hubs (u A) (u B)
    ⟨(partCharge_total s d A _).trans ha.1, (partCharge_total s d A _).trans ha.2⟩
    ⟨(partCharge_total s d B _).trans hb.1, (partCharge_total s d B _).trans hb.2⟩
  have cross (C D : GraphFKEdge R (R ⊕ R) M → Bool)
      (hC : binaryIncidence s d (binaryBit ∘ C) = 0)
      (hD : binaryIncidence s d (binaryBit ∘ D) = 0) (i : I C) (j : I D)
      (hi : u C i ≠ (0, 0)) (hj : u D j ≠ (0, 0)) (hne : u C i ≠ u D j) :
      ∃ r, visits C i r ∧ visits D j r := by
    obtain ⟨r, t, t', ht, ht'⟩ := hp.pair_contact C D hC hD i j hi hj hne
    exact ⟨r, ⟨t, ht⟩, t', ht'⟩
  let v := Sum.elim (u A) (u B)
  let f := Sum.elim (visits A) (visits B)
  have contact (i j : I A ⊕ I B) : v i ≠ (0, 0) → v j ≠ (0, 0) → v i ≠ v j →
      ∃ r, f i r ∧ f j r := by
    rcases i with i | i <;> rcases j with j | j
    · exact cross A A hA hA i j
    · exact cross A B hA hB i j
    · exact cross B A hB hA i j
    · exact cross B B hB hB i j
  let U (C : GraphFKEdge R (R ⊕ R) M → Bool) := {i : I C // (u C i).1 ≠ 0}
  let g : U A ⊕ U B → I A ⊕ I B := Sum.map Subtype.val Subtype.val
  have hg : ∀ j, v (g j) ≠ (0, 0) := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩) h <;> exact hi (congrArg Prod.fst h)
  obtain ⟨S, hS, hjoin⟩ := join_hubs v f g hg (.inl a) (.inr b) ha' hb' hab contact
  refine ⟨S, hS.trans (Nat.add_le_add_right ?_ _), ?_⟩
  · rw [Fintype.card_sum, two_mul]
    exact Nat.add_le_add hc hd
  intro ω hw c hcol
  have hca : fkColorCompatible s d A c := fun e he => hcol e (by simp [he])
  have hcb : fkColorCompatible s d B c := fun e he => hcol e (by simp [he])
  have hcω : fkColorCompatible s d ω c := fun e he => hcol e (by simp [he])
  let z := Sum.elim (fkClusterColorEquiv s d A ⟨c, hca⟩) (fkClusterColorEquiv s d B ⟨c, hcb⟩)
  have value : ∀ i r, f i r → ∃ t, c (r, t) = z i := by
    rintro (i | i) r ⟨t, rfl⟩ <;> exact ⟨t, rfl⟩
  obtain ⟨w, hw'⟩ := hjoin z (by
    intro i j r hr hi hj
    obtain ⟨t, ht⟩ := value i r hi
    obtain ⟨t', ht'⟩ := value j r hj
    rw [← ht, ← ht']
    exact hw.color_eq hcω (x := (r, t)) (y := (r, t')) hr rfl)
  have hx := color_charge_eq s d A (spatialSeam p) c hca w
    (fun i hi => hw' (.inl ⟨i, hi⟩))
  have hy := color_charge_eq s d B (spatialSeam p) c hcb w
    (fun i hi => hw' (.inr ⟨i, hi⟩))
  simp only [exteriorSpinXor, binaryBit_xor, add_mul, Finset.sum_add_distrib]
  rw [hx, hy, ha.1, hb.1, ZModModule.add_self]

end SpatialGrid

end TFIMCKG
