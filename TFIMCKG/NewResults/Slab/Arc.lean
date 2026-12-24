module

public import TFIMCKG.DisorderedLatticeMetric
public import Mathlib.Order.Interval.Finset.Fin
import TFIMCKG.DisorderedTorusBallChart

/-!
# Arcs of a periodic time mesh

Finite cycle geometry for the same-rod contact construction associated with
Appendix L.1.2, p. 154, L5713–L5723. A cut at `t` labels the step from `t`
to `t + 1`. The arc from `t` to `u` consists of vertices strictly after the
first cut up to and including the second cut.
-/

@[expose] public section
namespace TFIMCKG

variable {M r : ℕ} {t u x y a b : Fin (M + 1)}

/-- The clockwise interval `(t, u]`, empty if the cuts coincide. -/
def slabArc (t u : Fin (M + 1)) : Finset (Fin (M + 1)) :=
  (Finset.Ioc 0 (u - t)).map (Equiv.subRight t).symm.toEmbedding

theorem mem_slabArc :
    x ∈ slabArc t u ↔ 0 < (x - t).val ∧ (x - t).val ≤ (u - t).val := by
  rw [slabArc, Finset.mem_map_equiv, Finset.mem_Ioc]
  rfl

@[simp] theorem card_slabArc (t u : Fin (M + 1)) : (slabArc t u).card = (u - t).val := by
  rw [slabArc, Finset.card_map, Fin.card_Ioc, Fin.val_zero, Nat.sub_zero]

@[simp] theorem slabArc_self (t : Fin (M + 1)) : slabArc t t = ∅ := by
  rw [← Finset.card_eq_zero, card_slabArc, sub_self, Fin.val_zero]

theorem mem_slabArc_iff :
    x ∈ slabArc t u ↔ if t ≤ u then t < x ∧ x ≤ u else t < x ∨ x ≤ u := by
  rw [mem_slabArc]
  have hx := Fin.intCast_val_sub_eq_sub_add_ite x t
  have hu := Fin.intCast_val_sub_eq_sub_add_ite u t
  by_cases htx : t ≤ x <;> by_cases htu : t ≤ u <;>
    simp only [htx, htu, ite_true, ite_false] at hx hu ⊢ <;> omega

theorem compl_slabArc (htu : t ≠ u) : (slabArc t u)ᶜ = slabArc u t := by
  ext z
  rw [Finset.mem_compl, mem_slabArc_iff, mem_slabArc_iff]
  split_ifs <;> omega

/-- Periodic coordinate distance in lattice steps. -/
abbrev slabDist (a b : Fin (M + 1)) : ℕ := disorderedCoordinateDistance .periodic a b

theorem slabDist_eq_min (a b : Fin (M + 1)) : slabDist a b = min (b - a).val (a - b).val := by
  rw [slabDist, disorderedCoordinateDistance_periodic_sub, ← neg_sub b a, Fin.val_neg]
  split
  · rename_i h
    rw [h, Fin.val_zero, Nat.zero_min, Nat.zero_min]
  · rfl

/-- The only step entering a nonempty arc is the step at its first cut. -/
theorem slabArc_enter_iff (htu : t ≠ u) (k : Fin (M + 1)) :
    k ∉ slabArc t u ∧ k + 1 ∈ slabArc t u ↔ k = t := by
  have hpos : 0 < (u - t).val :=
    Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr (sub_ne_zero.mpr htu.symm))
  have hk : k = t ↔ (k - t).val = 0 := by rw [Fin.val_eq_zero_iff, sub_eq_zero]
  rw [mem_slabArc, mem_slabArc, add_sub_right_comm, Fin.val_add_one, hk]
  have hl := Fin.val_last M
  split <;> omega

/-- The only step leaving a nonempty arc is the step at its second cut. -/
theorem slabArc_leave_iff (htu : t ≠ u) (k : Fin (M + 1)) :
    k ∈ slabArc t u ∧ k + 1 ∉ slabArc t u ↔ k = u := by
  simpa only [← compl_slabArc htu, Finset.mem_compl, not_not] using
    slabArc_enter_iff htu.symm k

/-- The indicator changes precisely at the cuts, even when a cut is the last vertex. -/
theorem slabArc_jump_iff (htu : t ≠ u) (k : Fin (M + 1)) :
    decide (k ∈ slabArc t u) ≠ decide (k + 1 ∈ slabArc t u) ↔ k = t ∨ k = u := by
  rw [← slabArc_enter_iff htu, ← slabArc_leave_iff htu]
  by_cases hk : k ∈ slabArc t u <;> by_cases hk' : k + 1 ∈ slabArc t u <;> simp [hk, hk']

/-- Ordered cuts are recoverable from the vertices belonging to their nonempty arc. -/
theorem slabArc_injOn :
    Set.InjOn (fun p : Fin (M + 1) × Fin (M + 1) => slabArc p.1 p.2) {p | p.1 ≠ p.2} := by
  rintro ⟨t, u⟩ (htu : t ≠ u) ⟨v, w⟩ (hvw : v ≠ w) (h : slabArc t u = slabArc v w)
  refine Prod.ext ?_ ?_
  · change t = v
    rw [← slabArc_enter_iff hvw, ← h, slabArc_enter_iff htu]
  · change u = w
    rw [← slabArc_leave_iff hvw, ← h, slabArc_leave_iff htu]

open Fin.NatCast in
private theorem slab_chain (R : Fin (M + 1) → Fin (M + 1) → Prop) (hR : Equivalence R)
    (hxy : (x - t).val ≤ (y - t).val)
    (hstep : ∀ i, (x - t).val ≤ (i - t).val → (i - t).val < (y - t).val → R i (i + 1)) :
    R x y := by
  have h : ∀ k : ℕ, (x - t).val ≤ k → k ≤ (y - t).val → R x ((k : Fin (M + 1)) + t) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rw [Fin.cast_val_eq_self, sub_add_cancel]
      exact hR.refl _
    | succ k hk ih =>
      intro hky
      have hi : (((k : Fin (M + 1)) + t) - t).val = k := by
        rw [add_sub_cancel_right, Fin.val_cast_of_lt (by omega)]
      rw [Nat.cast_succ, add_right_comm]
      exact hR.trans (ih (by omega)) (hstep _ (hk.trans_eq hi.symm) (hi.trans_lt hky))
  simpa only [Fin.cast_val_eq_self, sub_add_cancel] using h _ hxy le_rfl

/-- A relation containing all internal successor steps connects the entire arc. -/
theorem slabArc_connected (R : Fin (M + 1) → Fin (M + 1) → Prop) (hR : Equivalence R)
    (hstep : ∀ i, i ∈ slabArc t u → i + 1 ∈ slabArc t u → R i (i + 1))
    (hx : x ∈ slabArc t u) (hy : y ∈ slabArc t u) : R x y := by
  wlog hxy : (x - t).val ≤ (y - t).val generalizing x y
  · exact hR.symm (this hy hx (le_of_not_ge hxy))
  rw [mem_slabArc] at hx hy
  refine slab_chain R hR hxy fun i hxi hiy => hstep i ?_ ?_
  · rw [mem_slabArc]
    omega
  · rw [mem_slabArc, add_sub_right_comm, Fin.val_add_one_of_lt' (by omega)]
    omega

/-- The complementary segment has the same connectivity property. -/
theorem slabArc_compl_connected (htu : t ≠ u)
    (R : Fin (M + 1) → Fin (M + 1) → Prop) (hR : Equivalence R)
    (hstep : ∀ i, i ∉ slabArc t u → i + 1 ∉ slabArc t u → R i (i + 1))
    (hx : x ∉ slabArc t u) (hy : y ∉ slabArc t u) : R x y := by
  have hmem (i) : i ∈ slabArc u t ↔ i ∉ slabArc t u := by
    rw [← compl_slabArc htu, Finset.mem_compl]
  exact slabArc_connected R hR (fun i hi hj => hstep i ((hmem _).mp hi) ((hmem _).mp hj))
    ((hmem _).mpr hx) ((hmem _).mpr hy)

/-- The tails of the steps of a shortest path between two contacts.
For antipodal contacts, use the forward path from `a` to `b`. -/
def slabSteps (a b : Fin (M + 1)) : Finset (Fin (M + 1)) :=
  if (b - a).val ≤ (a - b).val then
    (Finset.Iio (b - a)).map (Equiv.subRight a).symm.toEmbedding
  else
    (Finset.Iio (a - b)).map (Equiv.subRight b).symm.toEmbedding

@[simp] theorem card_slabSteps (a b : Fin (M + 1)) : (slabSteps a b).card = slabDist a b := by
  rw [slabSteps, slabDist_eq_min, min_def]
  split <;> rw [Finset.card_map, Fin.card_Iio]

private theorem eq_of_const_on_steps {α : Type*} (c : Fin (M + 1) → α)
    (hs : ∀ k ∈ (Finset.Iio (b - a)).map (Equiv.subRight a).symm.toEmbedding,
      c k = c (k + 1)) : c a = c b := by
  refine slab_chain (t := a) (x := a) (y := b) (fun i j => c i = c j)
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ (by simp) fun i _ hi => hs i ?_
  rw [Finset.mem_map_equiv, Finset.mem_Iio]
  exact hi

/-- Unequal colors force a change on some step in the chosen shortest path. -/
theorem exists_ne_succ_of_ne {α : Type*} (c : Fin (M + 1) → α) (h : c a ≠ c b) :
    ∃ k ∈ slabSteps a b, c k ≠ c (k + 1) := by
  by_contra! hs
  apply h
  unfold slabSteps at hs
  split at hs
  · exact eq_of_const_on_steps c hs
  · exact (eq_of_const_on_steps c hs).symm

/-- Ordered cuts separating the contacts, with at least `r` vertices in each color. -/
def slabArcPairs (r : ℕ) (a b : Fin (M + 1)) : Finset (Fin (M + 1) × Fin (M + 1)) :=
  Finset.univ.filter fun p => a ∈ slabArc p.1 p.2 ∧ b ∉ slabArc p.1 p.2 ∧
    r ≤ (slabArc p.1 p.2).card ∧ r ≤ (slabArc p.1 p.2)ᶜ.card

theorem mem_slabArcPairs {p : Fin (M + 1) × Fin (M + 1)} :
    p ∈ slabArcPairs r a b ↔ a ∈ slabArc p.1 p.2 ∧ b ∉ slabArc p.1 p.2 ∧
      r ≤ (slabArc p.1 p.2).card ∧ r ≤ (slabArc p.1 p.2)ᶜ.card := by
  rw [slabArcPairs, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

theorem ne_of_mem_slabArcPairs {p : Fin (M + 1) × Fin (M + 1)}
    (hp : p ∈ slabArcPairs r a b) : p.1 ≠ p.2 := by
  have ha := (mem_slabArcPairs.mp hp).1
  intro h
  rw [h, slabArc_self] at ha
  exact Finset.notMem_empty _ ha

theorem swap_mem_slabArcPairs {p : Fin (M + 1) × Fin (M + 1)}
    (hp : p ∈ slabArcPairs r a b) : p.swap ∈ slabArcPairs r b a := by
  have h := ne_of_mem_slabArcPairs hp
  obtain ⟨ha, hb, hc, hd⟩ := mem_slabArcPairs.mp hp
  rw [mem_slabArcPairs, Prod.fst_swap, Prod.snd_swap, ← compl_slabArc h,
    Finset.mem_compl, Finset.mem_compl, not_not, compl_compl]
  exact ⟨hb, ha, hd, hc⟩

theorem card_slabArcPairs_comm (r : ℕ) (a b : Fin (M + 1)) :
    (slabArcPairs r a b).card = (slabArcPairs r b a).card :=
  Finset.card_nbij' Prod.swap Prod.swap (fun _ hp => swap_mem_slabArcPairs hp)
    (fun _ hp => swap_mem_slabArcPairs hp) (fun _ _ => rfl) (fun _ _ => rfl)

theorem mem_slabArc_add_right_iff (a : Fin (M + 1)) :
    x ∈ slabArc (t + a) (u + a) ↔ x - a ∈ slabArc t u := by
  rw [mem_slabArc, mem_slabArc, add_sub_add_right_eq_sub, sub_sub, add_comm t a]

/- In coordinates based at `a`, place the end cut strictly before `b`, and
place the start cut in the band from `5 * r` (inclusive) to `6 * r` (exclusive). -/
private theorem slabArcPairs_of_offsets (hM : M + 1 = 8 * r) (hs : (b - a).val ≤ 4 * r)
    (hlo : 5 * r ≤ t.val) (hhi : t.val < 6 * r) (hu : u.val < (b - a).val) :
    (t + a, u + a) ∈ slabArcPairs r a b := by
  have hut : u < t := by omega
  have htu : t + a ≠ u + a := fun h => hut.ne' (add_right_cancel h)
  rw [mem_slabArcPairs]
  dsimp only
  rw [mem_slabArc_add_right_iff, mem_slabArc_add_right_iff, mem_slabArc_iff,
    mem_slabArc_iff, ite_eq_right (not_le_of_gt hut), ite_eq_right (not_le_of_gt hut),
    sub_self, compl_slabArc htu,
    card_slabArc, card_slabArc, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
    ← neg_sub t u, Fin.val_neg, ite_eq_right (sub_ne_zero.mpr hut.ne'), Fin.sub_val_of_le hut.le]
  exact ⟨Or.inr (Fin.zero_le _), by omega, by omega, by omega⟩

private theorem card_slabArcPairs_of_short (hM : M + 1 = 8 * r)
    (hs : (b - a).val ≤ 4 * r) : r * (b - a).val ≤ (slabArcPairs r a b).card := by
  let lo : Fin (M + 1) := ⟨5 * r, by omega⟩
  let hi : Fin (M + 1) := ⟨6 * r, by omega⟩
  calc
    r * (b - a).val = (Finset.Ico lo hi ×ˢ Finset.Iio (b - a)).card := by
      rw [Finset.card_product, Fin.card_Ico, Fin.card_Iio]
      congr 1
      change r = 6 * r - 5 * r
      omega
    _ ≤ (slabArcPairs r a b).card := by
      let e := Equiv.prodCongr (Equiv.addRight a) (Equiv.addRight a)
      refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
      intro p hp
      obtain ⟨ht, hu⟩ := Finset.mem_product.mp hp
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ht
      have hu' : p.2 < b - a := Finset.mem_Iio.mp hu
      exact slabArcPairs_of_offsets hM hs hlo hhi hu'

/-- For either ordering of the contacts, the number of distinct separating cuts
is at least the mesh scale times their periodic distance. -/
theorem mul_slabDist_le_card_slabArcPairs (hM : M + 1 = 8 * r) (a b : Fin (M + 1)) :
    r * slabDist a b ≤ (slabArcPairs r a b).card := by
  have h : (a - b).val = if b - a = 0 then 0 else M + 1 - (b - a).val := by
    rw [← neg_sub b a, Fin.val_neg]
  rw [slabDist_eq_min]
  rcases le_total (b - a).val (a - b).val with hle | hle
  · rw [min_eq_left hle]
    exact card_slabArcPairs_of_short hM (by split at h <;> omega)
  · rw [min_eq_right hle, card_slabArcPairs_comm]
    exact card_slabArcPairs_of_short hM (by split at h <;> omega)

end TFIMCKG
