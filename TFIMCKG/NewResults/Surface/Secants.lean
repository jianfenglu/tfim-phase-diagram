module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Secants and chords of discrete convex sequences

Appendix J.4.1, p. 127, L5094–5097 and J.4.3, p. 128, L5109–5114.
The secant estimate uses the first differences along multiples of a
positive height. The chord estimate needs no monotonicity.
-/

public section
namespace TFIMCKG

/-- Sampling the positive integers at heights `(j+1)*d` preserves midpoint convexity. -/
theorem midpoint_convex_progression {α : ℕ → ℝ}
    (hα : ∀ {a b c : ℕ}, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + c = b + b → 2 * α b ≤ α a + α c)
    {d : ℕ} (hd : 1 ≤ d) {a b c : ℕ} (habc : a + c = b + b) :
    2 * α ((b+1)*d) ≤ α ((a+1)*d) + α ((c+1)*d) := by
  apply hα (Nat.mul_pos (Nat.succ_pos a) hd) (Nat.mul_pos (Nat.succ_pos b) hd)
    (Nat.mul_pos (Nat.succ_pos c) hd)
  rw [← Nat.add_mul, ← Nat.add_mul, show a+1+(c+1) = b+1+(b+1) by omega]

/-- Equation (J.18). The drop to any multiple of the initial height is
at most the number of steps times the first drop. -/
theorem secant_mem_Icc_of_midpoint_convex {α : ℕ → ℝ}
    (hanti : AntitoneOn α (Set.Ici 1))
    (hα : ∀ {a b c : ℕ}, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + c = b + b → 2 * α b ≤ α a + α c)
    {d j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) :
    α d - α (j*d) ∈ Set.Icc 0 (((j : ℝ) - 1) * (α d - α (2*d))) := by
  have hdj : d ≤ j*d := Nat.le_mul_of_pos_left d hj
  refine ⟨sub_nonneg.mpr (hanti hd (hd.trans hdj) hdj), ?_⟩
  let Z (i : ℕ) := α ((i+1)*d)
  have hstep : Antitone fun i => Z i - Z (i+1) := by
    refine antitone_nat_of_succ_le fun i => ?_
    have h : 2 * Z (i+1) ≤ Z i + Z (i+1+1) :=
      midpoint_convex_progression hα hd (by omega)
    linarith only [h]
  have hu (i : ℕ) : Z 0 - Z i ≤ i * (Z 0 - Z 1) := by
    induction i with
    | zero => rw [sub_self, Nat.cast_zero, zero_mul]
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih, hstep (Nat.zero_le i)]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  rw [Nat.cast_succ, add_sub_cancel_right]
  simpa only [Z, zero_add, one_mul, one_add_one_eq_two] using hu i

/-- A minimum of a concave sequence lies above zero when both endpoints
vanish. Reflect the nearer endpoint about a minimizing index. -/
private theorem midpoint_concave_nonneg {D : ℕ → ℝ} {n : ℕ}
    (hconc : ∀ a b c : ℕ, a + c = b + b → D a + D c ≤ 2 * D b)
    (h₀ : D 0 = 0) (hn : D n = 0) (j : ℕ) (hj : j ≤ n) : 0 ≤ D j := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range (n+1)) D
    ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩
  refine le_trans ?_ (hmin j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have hi' := Finset.mem_range.mp hi
  by_cases h : i+i ≤ n
  · have he := hconc 0 i (i+i) (zero_add _)
    linarith only [he, h₀, hmin (i+i) (Finset.mem_range.mpr (by omega))]
  · have he := hconc (i+i-n) i n (by omega)
    linarith only [he, hn, hmin (i+i-n) (Finset.mem_range.mpr (by omega))]

/-- The affine chord on `[0,2m]` lies above a convex sequence. Its
deficit is at most twice the deficit at the center. -/
theorem chord_deficit_mem_Icc {Z : ℕ → ℝ}
    (hZ : ∀ {a b c : ℕ}, a + c = b + b → 2 * Z b ≤ Z a + Z c)
    {m : ℕ} (hm : 1 ≤ m) :
    let β := (Z (2*m) - Z 0) / ((2*m : ℕ) : ℝ)
    ∀ j : ℕ, j ≤ 2*m → Z 0 + j * β - Z j ∈ Set.Icc 0 (Z 0 + Z (2*m) - 2 * Z m) := by
  intro β
  let D (i : ℕ) := Z 0 + i * β - Z i
  have hconc (a b c : ℕ) (h : a + c = b + b) : D a + D c ≤ 2 * D b := by
    have he : (a:ℝ) + c = b + b := by exact_mod_cast h
    dsimp only [D]
    linarith only [hZ h, congrArg (· * β) he]
  have hβ : ((2*m : ℕ) : ℝ) * β = Z (2*m) - Z 0 :=
    mul_div_cancel₀ _ (by positivity)
  have h₀ : D 0 = 0 := by simp only [D, Nat.cast_zero, zero_mul, add_zero, sub_self]
  have hn : D (2*m) = 0 := by
    dsimp only [D]
    rw [hβ, add_sub_cancel, sub_self]
  have hnonneg := midpoint_concave_nonneg hconc h₀ hn
  intro j hj
  refine ⟨hnonneg j hj, ?_⟩
  have hmid : D j ≤ 2 * D m :=
    (le_add_of_nonneg_right (hnonneg (2*m-j) (Nat.sub_le _ _))).trans
      (hconc j m (2*m-j) (by omega))
  refine hmid.trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_ofNat] at hβ
  dsimp only [D]
  linarith only [hβ]

end TFIMCKG
