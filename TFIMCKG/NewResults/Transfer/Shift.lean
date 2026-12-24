module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spectral shifting on finite grids

Appendix K.1.2, pp. 146–147, L5519–5553. The grid starts at distance
`r - h` with bases `x i = λᵢ ^ h` and weights `u i = cᵢ * λᵢ ^ (r - h)`.
The trace bound controls how many bases are large. Successive differences
eliminate those bases, including repetitions. The local ratio bound controls
the remaining terms on a late block of the grid.
-/

public noncomputable section

namespace TFIMCKG

open Finset

variable {ι : Type*} {q R : ℝ} {x u v : ι → ℝ}

/-- One difference kills the term indexed by `i`. -/
private theorem column_difference [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∉ s)
    (x v : ι → ℝ) (c : ℝ) (n : ℕ) :
    c * (1 - x i) + ∑ k ∈ s, (x k - x i) * v k * x k ^ n =
      (c + ∑ k ∈ insert i s, v k * x k ^ (n + 1)) -
        x i * (c + ∑ k ∈ insert i s, v k * x k ^ n) := by
  have hd : ∑ k ∈ s, (x k - x i) * v k * x k ^ n =
      (∑ k ∈ s, v k * x k ^ (n + 1)) - x i * ∑ k ∈ s, v k * x k ^ n := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    ring
  rw [hd, sum_insert hi, sum_insert hi, pow_succ]
  ring

/-- A uniformly small block of length `s.card + 1` forces a small constant term.
The coefficients can have either sign and the bases need not be distinct. -/
private theorem column_constant_le (hq : q < 1) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ q)
    (m : ℕ) (s : Finset ι) (v : ι → ℝ) (c ε : ℝ) (hc : 0 ≤ c)
    (h : ∀ j ≤ s.card, |c + ∑ i ∈ s, v i * x i ^ (m + j)| ≤ ε) :
    c ≤ (2 / (1 - q)) ^ s.card * ε := by
  classical
  induction s using Finset.induction_on generalizing v c ε with
  | empty =>
    simpa only [sum_empty, add_zero, abs_of_nonneg hc, card_empty, pow_zero, one_mul]
      using h 0 (Nat.zero_le _)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at h ⊢
    have hi₁ := (hx i).2.trans hq.le
    have hd (j : ℕ) (hj : j ≤ s.card) :
        |c * (1 - x i) + ∑ k ∈ s, (x k - x i) * v k * x k ^ (m + j)| ≤ ε + ε := by
      rw [column_difference s i hi, Nat.add_assoc]
      refine (abs_sub _ _).trans (add_le_add (h _ (Nat.succ_le_succ hj)) ?_)
      rw [abs_mul, abs_of_nonneg (hx i).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hi₁).trans (h _ (Nat.le_succ_of_le hj))
    have hq' := sub_pos.mpr hq
    apply le_of_mul_le_mul_right _ hq'
    calc
      c * (1 - q) ≤ c * (1 - x i) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (hx i).2 _) hc
      _ ≤ (2 / (1 - q)) ^ s.card * (ε + ε) :=
        ih (fun k => (x k - x i) * v k) _ _ (mul_nonneg hc (sub_nonneg.mpr hi₁)) hd
      _ = (2 / (1 - q)) ^ s.card * ((2 / (1 - q) * (1 - q)) * ε) := by
        rw [div_mul_cancel₀ _ hq'.ne', two_mul]
      _ = _ := by rw [pow_succ]; ring

variable [Fintype ι]

/-- A finite column transform with the leading eigenvalue normalized to one. -/
@[expose] def columnTransform (x u : ι → ℝ) (n : ℕ) : ℝ :=
  1 + ∑ i, u i * x i ^ n

/-- Nonnegative weights and bases preserve the lower bound from the leading term. -/
theorem one_le_columnTransform (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    1 ≤ columnTransform x u n :=
  le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (hu i) (pow_nonneg (hx i) _))

/-- The positive transform decreases along the grid when the bases lie in `[0, 1]`. -/
theorem columnTransform_antitone (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hu : ∀ i, 0 ≤ u i) :
    Antitone (columnTransform x u) := by
  intro m n hmn
  exact add_le_add le_rfl (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hx i).1 (hx i).2 hmn) (hu i))

/-- The difference between successive ratio inequalities is a sum of squares
with nonnegative weights. -/
private theorem column_drop (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, 0 ≤ u i) (R : ℝ) (n : ℕ) :
    R * (columnTransform x u (n + 1) - R * columnTransform x u (n + 1 + 1)) ≤
      columnTransform x u n - R * columnTransform x u (n + 1) := by
  unfold columnTransform
  simp only [mul_add, mul_one, add_sub_add_comm, mul_sum, ← sum_sub_distrib]
  refine add_le_add ?_ (sum_le_sum fun i _ => ?_)
  · linarith only [sq_nonneg (1 - R)]
  · simp only [pow_succ]
    linarith only [mul_nonneg (mul_nonneg (hu i) (pow_nonneg (hx i) n))
      (sq_nonneg (1 - R * x i))]

/-- A bound on the initial ratio controls every later drop on the grid. -/
theorem columnTransform_le_pow_mul (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, 0 ≤ u i)
    (hR : 0 < R) (h₀ : columnTransform x u 0 ≤ R * columnTransform x u 1) (j k : ℕ) :
    columnTransform x u j ≤ R ^ k * columnTransform x u (j + k) := by
  have step (n : ℕ) : columnTransform x u n ≤ R * columnTransform x u (n + 1) := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      have h := (column_drop hx hu R n).trans (sub_nonpos.mpr ih)
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h hR)
  induction k with
  | zero => simp only [pow_zero, one_mul, add_zero, le_refl]
  | succ k ih =>
    rw [pow_succ, mul_assoc, ← Nat.add_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (step (j + k)) (pow_nonneg hR.le k))

private theorem exists_columnTransform_lt (hq₀ : 0 ≤ q) (hq : q < 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ q) (hu : ∀ i, 0 ≤ u i) {H : ℝ} (hH : 1 < H) :
    ∃ n, columnTransform x u n < H := by
  have h₀ := zero_lt_one.trans_le (one_le_columnTransform (fun i => (hx i).1) hu 0)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hH) h₀) hq
  have hs : ∑ i, u i * x i ^ n ≤ q ^ n * columnTransform x u 0 := by
    simp only [columnTransform, pow_zero, mul_one, mul_add, mul_sum]
    refine le_add_of_nonneg_of_le (pow_nonneg hq₀ n) (sum_le_sum fun i _ => ?_)
    rw [mul_comm (q ^ n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx i).1 (hx i).2 n) (hu i)
  refine ⟨n, ?_⟩
  unfold columnTransform
  exact add_lt_of_lt_sub_left (hs.trans_lt ((lt_div_iff₀ h₀).mp hn))

/-- The trace budget bounds the number of indices at or above the cutoff, counted
with multiplicity. -/
private theorem column_count_le {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    (hx : ∀ i, 0 ≤ x i) (htr : ∑ i, x i ≤ T) :
    (univ.filter fun i => δ ≤ x i).card ≤ ⌊T / δ⌋₊ := by
  refine (Nat.le_floor_iff (div_nonneg hT hδ.le)).mpr ((le_div_iff₀ hδ).mpr ?_)
  rw [← nsmul_eq_mul]
  exact ((card_nsmul_le_sum _ x δ fun i hi => (mem_filter.mp hi).2).trans
    (sum_le_univ_sum_of_nonneg hx)).trans htr

/-- After `l` more steps, the discarded part of the signed transform costs
at most `δ ^ l` times the earlier positive transform. -/
private theorem column_filter_le {δ : ℝ} (hδ : 0 ≤ δ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hv : ∀ i, |v i| ≤ u i) (j l k : ℕ) :
    |1 + ∑ i with δ ≤ x i, v i * x i ^ (j + l + k)| ≤
      |columnTransform x v (j + l + k)| + δ ^ l * columnTransform x u j := by
  have hu (i : ι) := (abs_nonneg _).trans (hv i)
  have he : 1 + ∑ i with δ ≤ x i, v i * x i ^ (j + l + k) =
      columnTransform x v (j + l + k) - ∑ i with ¬δ ≤ x i, v i * x i ^ (j + l + k) := by
    unfold columnTransform
    rw [← sum_filter_add_sum_filter_not univ (fun i => δ ≤ x i),
      ← add_assoc, add_sub_cancel_right]
  rw [he]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ i with ¬δ ≤ x i, |v i * x i ^ (j + l + k)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i with ¬δ ≤ x i, δ ^ l * (u i * x i ^ j) := by
      refine sum_le_sum fun i hi => ?_
      have hxi := (not_le.mp (mem_filter.mp hi).2).le
      have hp : x i ^ (j + l + k) ≤ x i ^ j * δ ^ l := by
        refine (pow_le_pow_of_le_one (hx i).1 (hx i).2 (Nat.le_add_right _ _)).trans ?_
        rw [pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx i).1 hxi l)
          (pow_nonneg (hx i).1 j)
      rw [abs_mul, abs_of_nonneg (pow_nonneg (hx i).1 _)]
      exact (mul_le_mul (hv i) hp (pow_nonneg (hx i).1 _) (hu i)).trans_eq (by ring)
    _ ≤ ∑ i, δ ^ l * (u i * x i ^ j) :=
      sum_le_univ_sum_of_nonneg fun i =>
        mul_nonneg (pow_nonneg hδ _) (mul_nonneg (hu i) (pow_nonneg (hx i).1 _))
    _ ≤ δ ^ l * columnTransform x u j := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (pow_nonneg hδ _)

/-- If the bases below the cutoff contribute at most `1 / H` throughout the
block, the positive transform must fall below `H` by its end. -/
private theorem column_block_lt {δ H : ℝ} {j l N : ℕ}
    (hq : q < 1) (hK : 1 ≤ 2 / (1 - q)) (hδ : 0 ≤ δ) (hH : 0 < H)
    (hgap : (2 / (1 - q)) ^ N * (1 / H + 1 / H) < 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ q) (hv : ∀ i, |v i| ≤ u i)
    (hN : (univ.filter fun i => δ ≤ x i).card ≤ N)
    (hF : ∀ n, 0 ≤ columnTransform x v n ∧ columnTransform x v n ≤ 1 / columnTransform x u n)
    (hsmall : δ ^ l * columnTransform x u j ≤ 1 / H) :
    columnTransform x u (j + l + N) < H := by
  by_contra! hlarge
  let s := univ.filter fun i => δ ≤ x i
  have hx₁ (i : ι) : 0 ≤ x i ∧ x i ≤ 1 := ⟨(hx i).1, (hx i).2.trans hq.le⟩
  have ha := columnTransform_antitone hx₁ (fun i => (abs_nonneg _).trans (hv i))
  have hb (k : ℕ) (hk : k ≤ s.card) :
      |1 + ∑ i ∈ s, v i * x i ^ (j + l + k)| ≤ 1 / H + 1 / H := by
    refine (column_filter_le hδ hx₁ hv j l k).trans (add_le_add ?_ hsmall)
    rw [abs_of_nonneg (hF _).1]
    exact (hF _).2.trans (one_div_le_one_div_of_le hH
      (hlarge.trans (ha (Nat.add_le_add_left (hk.trans hN) _))))
  have hc := column_constant_le hq hx (j + l) s v 1 _ zero_le_one hb
  exact hgap.not_ge (hc.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hK hN) (by positivity)))

/-- Finite-grid spectral shifting (K.1.2). The common bound is chosen before
the spectrum, its cardinality, and both families of coefficients. The initial
ratio corresponds to `R = exp C` on the grid starting at `r - h`. -/
theorem exists_columnTransform_one_le (q T R : ℝ)
    (hq₀ : 0 ≤ q) (hq : q < 1) (hT : 0 ≤ T) (hR : 1 ≤ R) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (ι : Type) [Fintype ι] (x u v : ι → ℝ),
      (∀ i, 0 ≤ x i ∧ x i ≤ q) → (∑ i, x i) ≤ T → (∀ i, |v i| ≤ u i) →
      columnTransform x u 0 ≤ R * columnTransform x u 1 →
      (∀ n, 0 ≤ columnTransform x v n ∧ columnTransform x v n ≤ 1 / columnTransform x u n) →
      columnTransform x u 1 ≤ B := by
  have hR₀ := zero_lt_one.trans_le hR
  let δ := 1 / (2 * R)
  let N := ⌊T / δ⌋₊
  let K := 2 / (1 - q)
  let H := 2 * K ^ N + 1
  have hδ : 0 < δ := by unfold δ; positivity
  have hδR : δ * R < 1 := by
    unfold δ
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith only [hR₀]
  have hK : 1 ≤ K := by
    unfold K
    rw [le_div_iff₀ (sub_pos.mpr hq)]
    linarith only [hq₀]
  have hK₀ := zero_lt_one.trans_le hK
  have hH : 1 < H := lt_add_of_pos_left _ (by positivity)
  have hH₀ := zero_lt_one.trans hH
  have hgap : K ^ N * (1 / H + 1 / H) < 1 := by
    rw [← add_div, ← mul_div_assoc, div_lt_one hH₀]
    unfold H
    linarith only
  have hfac := mul_pos (pow_pos hR₀ (N + 1)) hH₀
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (div_pos (div_pos zero_lt_one hH₀) hfac) hδR
  have htail : δ ^ l * (R ^ (l + N + 1) * H) ≤ 1 / H := by
    calc
      _ = (δ * R) ^ l * (R ^ (N + 1) * H) := by
        rw [Nat.add_assoc, pow_add, mul_pow]
        ring
      _ ≤ _ := ((lt_div_iff₀ hfac).mp hl).le
  refine ⟨R ^ (l + N) * H, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hH.le, ?_⟩
  intro ι _ x u v hx htr hv h₀ hF
  have hx₀ (i : ι) := (hx i).1
  have hu (i : ι) := (abs_nonneg _).trans (hv i)
  have hN := column_count_le hT hδ hx₀ htr
  have ha := columnTransform_antitone (fun i => ⟨hx₀ i, (hx i).2.trans hq.le⟩) hu
  have hdrop := columnTransform_le_pow_mul hx₀ hu hR₀ h₀
  -- A crossing from above H to below H would produce a forbidden block.
  have hprev (j : ℕ) (hj : columnTransform x u (j + l + N + 1) ≤ H) :
      columnTransform x u (j + l + N) ≤ H := by
    have hj' : columnTransform x u j ≤ R ^ (l + N + 1) * H := by
      refine (hdrop j (l + N + 1)).trans ?_
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact mul_le_mul_of_nonneg_left hj (pow_nonneg hR₀.le _)
    exact (column_block_lt hq hK hδ.le hH₀ hgap hx hv hN hF
      ((mul_le_mul_of_nonneg_left hj' (pow_nonneg hδ.le l)).trans htail)).le
  obtain ⟨k, hk⟩ := exists_columnTransform_lt hq₀ hq hx hu hH
  have hstart : columnTransform x u (l + N) ≤ H := by
    refine Nat.decreasingInduction (motive := fun i _ => columnTransform x u (l + N + i) ≤ H)
      (fun i _ hi => ?_) ((ha (Nat.le_add_left k _)).trans hk.le) (Nat.zero_le k)
    rw [Nat.add_comm (l + N), ← Nat.add_assoc]
    rw [← Nat.add_assoc, Nat.add_comm (l + N), ← Nat.add_assoc] at hi
    exact hprev _ hi
  refine (ha (Nat.zero_le 1)).trans ((hdrop 0 (l + N)).trans ?_)
  rw [Nat.zero_add]
  exact mul_le_mul_of_nonneg_left hstart (pow_nonneg hR₀.le _)

end TFIMCKG
