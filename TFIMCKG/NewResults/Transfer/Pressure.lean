module

public import TFIMCKG.NewResults.Transfer.Shift
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite bound for aligned pressure records

Appendix K.3.3, p. 149, L5611–5629. Choose a common number of height steps
before fixing a cutoff or a spectrum. A telescoping sum finds a step with
bounded logarithmic drop. Spectral shifting bounds the return there and the
remaining steps relax the signed and unsigned transforms toward one.
Strong induction on width then gives the finite version of (K.10).
-/

public section

namespace TFIMCKG

open Finset

section Grid

variable {ι : Type*} [Fintype ι] {x u v : ι → ℝ}

/-- Restrict a column transform to a grid of stride `h` starting at `r`. -/
theorem columnTransform_grid (x u : ι → ℝ) (r h n : ℕ) :
    columnTransform (fun i => x i ^ h) (fun i => u i * x i ^ r) n =
      columnTransform x u (r + n * h) := by
  rw [Nat.mul_comm n h]
  simp only [columnTransform, pow_add, pow_mul, mul_assoc]

/-- The unsigned spectral tail dominates the signed one (L5623). -/
theorem abs_columnTransform_sub_one_le (hx : ∀ i, 0 ≤ x i) (hv : ∀ i, |v i| ≤ u i)
    (m : ℕ) : |columnTransform x v m - 1| ≤ columnTransform x u m - 1 := by
  simp only [columnTransform, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg (hx i) _)]
  exact mul_le_mul_of_nonneg_right (hv i) (pow_nonneg (hx i) _)

/-- Each full block of `h` extra steps gives a factor `q` on the spectral tail
(L5624). The final step need not be on the same grid. -/
theorem columnTransform_sub_one_le_pow_mul {h r k m : ℕ} {q : ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 ∧ x i ^ h ≤ q) (hu : ∀ i, 0 ≤ u i)
    (hm : r + k * h ≤ m) :
    columnTransform x u m - 1 ≤ q ^ k * (columnTransform x u r - 1) := by
  simp only [columnTransform, add_sub_cancel_left, mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨hi, hi', hiq⟩ := hx i
  calc
    _ ≤ u i * x i ^ (r + k * h) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi hi' hm) (hu i)
    _ = (x i ^ h) ^ k * (u i * x i ^ r) := by
      rw [pow_add, Nat.mul_comm k h, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hi h) hiq k)
      (mul_nonneg (hu i) (pow_nonneg hi r))

end Grid

/-- A bounded average logarithmic drop yields a local ratio on one of the
first `N` steps, with no convexity assumption. -/
private theorem exists_grid_ratio_le {a : ℕ → ℝ} {N j : ℕ} {M : ℝ} (h : ℕ)
    (ha : ∀ n, 1 ≤ a n) (hN : 1 ≤ N) (hj : Real.log (a j) ≤ N * M) :
    ∃ k < N, a (j + k * h) ≤ Real.exp M * a (j + k * h + h) := by
  let f (k : ℕ) := Real.log (a (j + k * h))
  have hsum : ∑ k ∈ range N, (f k - f (k + 1)) ≤ ∑ _ ∈ range N, M := by
    rw [sum_range_sub', sum_const, card_range, nsmul_eq_mul]
    refine (sub_le_self _ (Real.log_nonneg (ha _))).trans ?_
    simpa only [f, zero_mul, Nat.add_zero] using hj
  obtain ⟨k, hk, hd⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by omega)) hsum
  have hp (n : ℕ) := zero_lt_one.trans_le (ha n)
  refine ⟨k, mem_range.mp hk, (Real.log_le_log_iff (hp _) (mul_pos (Real.exp_pos _) (hp _))).mp ?_⟩
  rw [Real.log_mul (Real.exp_pos _).ne' (hp _).ne', Real.log_exp]
  simpa only [f, Nat.succ_mul, ← Nat.add_assoc] using sub_le_iff_le_add.mp hd

private theorem log_sub_log_le_two {a b : ℝ} (ha : 1 ≤ a)
    (hb : |b - 1| ≤ a - 1) (h : a - 1 ≤ 1 / 2) : Real.log a - Real.log b ≤ 2 := by
  have ha' := zero_lt_one.trans_le ha
  have hb' : 0 < b := by linarith only [(abs_le.mp hb).1, h]
  have hdiv : a / b ≤ 3 :=
    (div_le_iff₀ hb').mpr (by linarith only [(abs_le.mp hb).1, h])
  rw [← Real.log_div ha'.ne' hb'.ne']
  exact (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans (by linarith only [hdiv])

/-- Uniform relaxation after a logarithmic bound at the start of a block.
The same step count works for every finite spectrum, starting distance and
height. At least `N` steps remain after the application of spectral shifting. -/
theorem exists_columnTransform_log_sub_log_le (q T M : ℝ)
    (hq₀ : 0 ≤ q) (hq : q < 1) (hT : 0 ≤ T) (hM : 0 ≤ M) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (h : ℕ) (ι : Type) [Fintype ι] (x u v : ι → ℝ),
      (∀ i, 0 ≤ x i ∧ x i ≤ 1 ∧ x i ^ h ≤ q) → (∑ i, x i ^ h) ≤ T →
      (∀ i, |v i| ≤ u i) →
      (∀ n ≥ 1, 0 ≤ columnTransform x v n ∧ columnTransform x v n ≤ 1 / columnTransform x u n) →
      ∀ j w : ℕ, 1 ≤ j → j + 2 * (N * h) ≤ w →
      Real.log (columnTransform x u j) ≤ N * M →
      Real.log (columnTransform x u w) - Real.log (columnTransform x v w) ≤ 2 := by
  obtain ⟨D, hD, hshift⟩ := exists_columnTransform_one_le q T (Real.exp M)
    hq₀ hq hT (Real.one_le_exp hM)
  have hD₀ := zero_lt_one.trans_le hD
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hD₀) hq
  let N := n + 1
  have hN : 1 ≤ N := Nat.succ_pos _
  have htail : q ^ N * D ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq₀ hq.le (Nat.le_succ n)) hD₀.le).trans
      ((lt_div_iff₀ hD₀).mp hn).le
  refine ⟨N, hN, ?_⟩
  intro h ι _ x u v hx htr hv hb j w hj hw hstart
  have hx₀ (i : ι) := (hx i).1
  have hu (i : ι) := (abs_nonneg _).trans (hv i)
  have ha := one_le_columnTransform hx₀ hu
  obtain ⟨k, hk, hratio⟩ := exists_grid_ratio_le h ha hN hstart
  let r := j + k * h
  have hmid : columnTransform x u (r + h) ≤ D := by
    have hd := hshift ι (fun i => x i ^ h) (fun i => u i * x i ^ r) (fun i => v i * x i ^ r)
      (fun i => ⟨pow_nonneg (hx₀ i) _, (hx i).2.2⟩) htr
    simp only [columnTransform_grid, zero_mul, Nat.add_zero, one_mul] at hd
    refine hd (fun i => ?_) hratio (fun m => hb _ ?_)
    · rw [abs_mul, abs_of_nonneg (pow_nonneg (hx₀ i) _)]
      exact mul_le_mul_of_nonneg_right (hv i) (pow_nonneg (hx₀ i) _)
    · unfold r
      omega
  have hsteps : r + h + N * h ≤ w := by
    have hh := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at hh
    unfold r
    omega
  refine log_sub_log_le_two (ha w) (abs_columnTransform_sub_one_le hx₀ hv w)
    ((columnTransform_sub_one_le_pow_mul hx hu hsteps).trans ?_)
  exact (mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans hmid)
    (pow_nonneg hq₀ N)).trans htail

/-- For sufficiently large width, the height chosen by integer division is
admissible and the aspect ratio is within a factor of two of `4 * N`. -/
private theorem exists_pressure_height {H N w : ℕ} (hN : 1 ≤ N)
    (hw : 4 * N * (H + 3) ≤ w) :
    ∃ h : ℕ, 3 ≤ h ∧ H ≤ h ∧ h ≤ w ∧ 4 * (N * h) ≤ w ∧ w ≤ 8 * (N * h) := by
  let h := w / (4 * N)
  have hp : 0 < 4 * N := by omega
  have hh : H + 3 ≤ h := (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_comm _ _).trans_le hw)
  refine ⟨h, by omega, by omega, Nat.div_le_self _ _, ?_, ?_⟩
  · rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  · calc
      w ≤ 4 * N * (h + 1) := (Nat.lt_mul_div_succ w hp).le
      _ ≤ 4 * N * (h + h) := Nat.mul_le_mul_left _ (by omega)
      _ = 8 * (N * h) := by ring

/-- Use the inductive bound at the shorter width `N * h` to pay for the
initial logarithm. The loss per step is independent of `N`. -/
private theorem log_le_of_pressure_bound {N h : ℕ} {C A a X z : ℝ}
    (hN : 1 ≤ N) (hh : 0 < h) (hC : 0 ≤ C)
    (hind : ((N * h : ℕ) : ℝ) * z ≤ A * N ^ 2)
    (ha : Real.log a ≤ X) (he : |X - h * z| ≤ C * (1 + ((N * h : ℕ) : ℝ) / h)) :
    Real.log a ≤ N * (A + 2 * C) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hz : (h : ℝ) * z ≤ A * N := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hN')
    rw [← mul_assoc, ← Nat.cast_mul]
    exact hind.trans_eq (by ring)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ hh'.ne'] at he
  calc
    Real.log a ≤ X := ha
    _ ≤ C * (1 + N) + h * z := sub_le_iff_le_add.mp (abs_sub_le_iff.mp he).1
    _ ≤ C * ((N : ℝ) + N) + A * N :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hN' le_rfl) hC) hz
    _ = N * (A + 2 * C) := by ring

/-- Return from the wall bound to the width times the pressure. -/
private theorem mul_pressure_le_of_wall_bound {w N h : ℕ} {C X z : ℝ}
    (hN : 1 ≤ N) (hh : 0 < h) (hw : w ≤ 8 * (N * h))
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hX : X ≤ 1)
    (he : |X - h * z| ≤ C * (1 + (w : ℝ) / h)) :
    (w : ℝ) * z ≤ 8 * (1 + 9 * C) * N ^ 2 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hw' : (w : ℝ) ≤ 8 * N * h := by
    rw [mul_assoc]
    exact_mod_cast hw
  have hprice : (h : ℝ) * z ≤ (1 + 9 * C) * N := by
    calc
      _ ≤ C * (1 + (w : ℝ) / h) + X := sub_le_iff_le_add.mp (abs_sub_le_iff.mp he).2
      _ ≤ C * ((N : ℝ) + 8 * N) + N :=
        add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add hN' ((div_le_iff₀ hh').mpr hw')) hC) (hX.trans hN')
      _ = _ := by ring
  calc
    _ ≤ 8 * N * h * z := mul_le_mul_of_nonneg_right hw' hz
    _ = 8 * N * (h * z) := mul_assoc _ _ _
    _ ≤ 8 * N * ((1 + 9 * C) * N) := mul_le_mul_of_nonneg_left hprice (by positivity)
    _ = _ := by ring

/-- Finite-volume scalar form of (K.10). The pressure bound is independent
of the volume cutoff, the pressure sequence, and all the finite spectral
representations. The comparison estimates are needed only at widths up to
`L`, independently of the height at which the spectrum is chosen. -/
theorem exists_aligned_pressure_bound_of_inputs (K C q T : ℝ) (H : ℕ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hq₀ : 0 ≤ q) (hq : q < 1) (hT : 0 ≤ T) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (L : ℕ) (ξ : ℕ → ℝ),
      (∀ w : ℕ, 1 ≤ w → w ≤ L → 0 ≤ ξ w ∧ ξ w ≤ K) →
      (∀ h : ℕ, 3 ≤ h → H ≤ h → h ≤ L →
        ∃ (ι : Type) (_ : Fintype ι) (x u v : ι → ℝ) (Ξ : ℕ → ℝ),
          (∀ i, 0 ≤ x i ∧ x i ≤ 1 ∧ x i ^ h ≤ q) ∧ (∑ i, x i ^ h) ≤ T ∧
          (∀ i, |v i| ≤ u i) ∧
          (∀ n ≥ 1, 0 < columnTransform x v n ∧
            columnTransform x v n ≤ 1 / columnTransform x u n) ∧
          ∀ w : ℕ, 1 ≤ w → w ≤ L →
            Real.log (columnTransform x u (w + 1)) ≤ Ξ w ∧
            2 * Ξ w ≤ Real.log (columnTransform x u (w + 1)) -
              Real.log (columnTransform x v (w + 1)) ∧
            |Ξ w - h * ξ w| ≤ C * (1 + (w : ℝ) / h)) →
      ∀ w : ℕ, 1 ≤ w → w ≤ L → (w : ℝ) * ξ w ≤ B := by
  let A : ℝ := max (4 * K * (H + 3)) (8 * (1 + 9 * C))
  have hA : 1 ≤ A :=
    (show 1 ≤ 8 * (1 + 9 * C) by linarith only [hC]).trans (le_max_right _ _)
  obtain ⟨N, hN, hrelax⟩ := exists_columnTransform_log_sub_log_le q T (A + 2 * C)
    hq₀ hq hT (add_nonneg (zero_le_one.trans hA) (by positivity))
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨A * N ^ 2, one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hN'), ?_⟩
  intro L ξ hξ hspec w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hw hwL
    obtain ⟨hz, hzK⟩ := hξ w hw hwL
    by_cases hsmall : w < 4 * N * (H + 3)
    · have hw' : (w : ℝ) ≤ 4 * N * (H + 3) := by exact_mod_cast hsmall.le
      calc
        _ ≤ (w : ℝ) * K := mul_le_mul_of_nonneg_left hzK (Nat.cast_nonneg _)
        _ ≤ 4 * N * (H + 3) * K := mul_le_mul_of_nonneg_right hw' hK
        _ = 4 * K * (H + 3) * N := by ring
        _ ≤ A * N ^ 2 := mul_le_mul (le_max_left _ _) (le_self_pow₀ hN' (by decide))
          (Nat.cast_nonneg _) (zero_le_one.trans hA)
    obtain ⟨h, hh, hH, hhw, hlow, hhigh⟩ := exists_pressure_height hN (le_of_not_gt hsmall)
    obtain ⟨ι, inst, x, u, v, Ξ, hx, htr, hv, hb, hΞ⟩ := hspec h hh hH (hhw.trans hwL)
    have hj : 1 ≤ N * h := Nat.mul_pos hN (by omega)
    have hjw : N * h < w := by omega
    have hjL := hjw.le.trans hwL
    obtain ⟨hlog, _, he⟩ := hΞ (N * h) hj hjL
    have hstart := log_le_of_pressure_bound hN (by omega : 0 < h) hC
      (ih _ hjw hj hjL) hlog he
    have hwall := hrelax h ι x u v hx htr hv
      (fun n hn => ⟨(hb n hn).1.le, (hb n hn).2⟩)
      (N * h + 1) (w + 1) (by omega) (by omega) hstart
    obtain ⟨_, hupper, herr⟩ := hΞ w hw hwL
    have hX : Ξ w ≤ 1 := by linarith only [hupper.trans hwall]
    exact (mul_pressure_le_of_wall_bound hN (by omega) hhigh hC hz hX herr).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end TFIMCKG
