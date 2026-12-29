module

public import TFIMCKG.Unconditional.Unique.Bands
public import TFIMCKG.ScalarKMS

/-!
# The two block estimators

The argument of the affine map is the indicator of a clear block, or
its conditional probability. For a rod we test for every time link
being open. For a bridge we test for at least one spatial link being
open. The normalizations use the exact finite mesh probabilities.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Unique
open scoped Classical

def bridgeClear (n : ℕ) (K : ℝ) := Real.exp (-2*K / 2^n)
def rodClear (M w : ℕ) (g : ℝ) := (1 - Real.tanh (g / ((M:ℝ)+1)))^w

def slope (M n w : ℕ) (K g : ℝ) (time : Bool) : ℝ :=
  if time then 2 / rodClear M w g else -(2 / (1 - bridgeClear n K))

def offset (n : ℕ) (K : ℝ) (time : Bool) : ℝ :=
  if time then -1 else 2 / (1 - bridgeClear n K) - 1

def response (M n w : ℕ) (K g : ℝ) (time : Bool) (p : ℝ) : ℝ :=
  slope M n w K g time * p + offset n K time

def cap (n : ℕ) (K g : ℝ) := 1 + 2 / (1 - bridgeClear n K) + 2 / bridgeClear n g

variable {M n w j : ℕ} {K g : ℝ}

private theorem bridgeClear_lt (n : ℕ) (hK : 0 < K) : bridgeClear n K < 1 := by
  rw [bridgeClear, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

private theorem scaled_exp (hM : M+1 = 2^n*w) (K : ℝ) :
    Real.exp (-2 * (K / ((M:ℝ)+1))) ^ w = bridgeClear n K := by
  rw [← Real.exp_nat_mul, bridgeClear, ← Nat.cast_add_one, hM, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have hw := width_pos hM
  congr 1
  field_simp

private theorem rodClear_lower (hM : M+1 = 2^n*w) (hg : 0 < g) :
    bridgeClear n g ≤ rodClear M w g := by
  rw [← scaled_exp hM g, rodClear]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have hx : 0 ≤ g / ((M:ℝ)+1) := by positivity
  have ht : 0 ≤ Real.tanh (g / ((M:ℝ)+1)) := by
    rw [Real.tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self hx))) (by positivity)
  rw [← exp_neg_two_mul_one_add_tanh]
  exact le_mul_of_one_le_right (Real.exp_pos _).le (by simpa using ht)

theorem cap_nonneg (n : ℕ) (hK : 0 < K) (g : ℝ) : 0 ≤ cap n K g := by
  have hp := sub_pos.mpr (bridgeClear_lt n hK)
  have hq : 0 < bridgeClear n g := Real.exp_pos _
  unfold cap
  positivity

theorem abs_response (hM : M+1 = 2^n*w) (hK : 0 < K) (hg : 0 < g)
    (time : Bool) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    |response M n w K g time x| ≤ cap n K g := by
  have hp : 0 < 2 / (1 - bridgeClear n K) :=
    div_pos (by norm_num) (sub_pos.mpr (bridgeClear_lt n hK))
  have hg' : 0 < bridgeClear n g := Real.exp_pos _
  have hr := rodClear_lower hM hg
  have ht : 0 < 2 / rodClear M w g := div_pos (by norm_num) (hg'.trans_le hr)
  have hq := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hg' hr
  rcases hx with rfl | rfl <;> cases time <;>
    simp only [response, slope, offset, cap, Bool.false_eq_true, ite_false, ite_true,
      mul_zero, mul_one, abs_le] <;> constructor <;> linarith

def bridgeValue (M n w : ℕ) (K g : ℝ) (j : ℕ) (A B : Fin (M+1) → Bool) : ℝ :=
  response M n w K g false
    (∏ i ∈ band M n j, if A i = B i then Real.exp (-2 * (K / ((M:ℝ)+1))) else 1)

def rodValue (M n w : ℕ) (K g : ℝ) (j : ℕ) (A : Fin (M+1) → Bool) : ℝ :=
  response M n w K g true
    (∏ i ∈ band M n j, if A i = A (i+1) then 1 - Real.tanh (g / ((M:ℝ)+1)) else 0)

theorem abs_bridgeValue (hM : M+1 = 2^n*w) (hj : j < 2^n) (hK : 0 < K) (g : ℝ)
    (A B : Fin (M+1) → Bool) : |bridgeValue M n w K g j A B| ≤ 1 := by
  let c := Real.exp (-2 * (K / ((M:ℝ)+1)))
  have hc : c ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  let p (i : Fin (M+1)) := if A i = B i then c else 1
  have hp (i) : c ≤ p i := by unfold p; split <;> first | exact hc | exact le_rfl
  have hu (i) : p i ≤ 1 := by unfold p; split <;> first | exact hc | exact le_rfl
  have hl : bridgeClear n K ≤ ∏ i ∈ band M n j, p i := by
    rw [← scaled_exp hM K, ← band_card hM hj, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun i _ => hp i)
  have ht : (∏ i ∈ band M n j, p i) ≤ 1 := Finset.prod_le_one₀
    (fun i _ => (Real.exp_pos _).le.trans (hp i)) (fun i _ => hu i)
  have h := sub_pos.mpr (bridgeClear_lt n hK)
  change |-(2 / (1 - bridgeClear n K)) * (∏ i ∈ band M n j, p i) +
    (2 / (1 - bridgeClear n K) - 1)| ≤ 1
  rw [abs_le]
  constructor <;> field_simp <;> linarith


theorem bridgeValue_eq (hM : M+1 = 2^n*w) (hj : j < 2^n) (hK : 0 < K) (g : ℝ)
    (A B : Fin (M+1) → Bool) (u v : Bool)
    (ha : ∀ i ∈ band M n j, A i = u) (hb : ∀ i ∈ band M n j, B i = v) :
    bridgeValue M n w K g j A B = spin u * spin v := by
  have hp : 0 < 1 - bridgeClear n K := sub_pos.mpr (bridgeClear_lt n hK)
  have he : (∏ i ∈ band M n j, if A i = B i then Real.exp (-2 * (K / ((M:ℝ)+1))) else 1) =
      if u = v then bridgeClear n K else 1 := by
    rw [← scaled_exp hM K, ← band_card hM hj]
    by_cases h : u = v
    · rw [ite_eq_left h, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => ite_eq_left ((ha i hi).trans (h.trans (hb i hi).symm))
    · rw [ite_eq_right h]
      exact Finset.prod_eq_one fun i hi => ite_eq_right (by rwa [ha i hi, hb i hi])
  unfold bridgeValue
  rw [he]
  cases u <;> cases v <;> norm_num [spin, response, slope, offset] <;> field_simp <;> ring

theorem rodValue_eq (hM : M+1 = 2^n*w) (hj : j < 2^n) (K g : ℝ)
    (A : Fin (M+1) → Bool) :
    rodValue M n w K g j A = if ∀ i ∈ band M n j, A i = A (i+1) then 1 else -1 := by
  unfold rodValue response slope offset
  simp only [ite_true]
  split
  · rename_i h
    have hp : rodClear M w g ≠ 0 := (pow_pos (sub_pos.mpr (Real.tanh_lt_one _)) w).ne'
    have he : (∏ i ∈ band M n j,
        if A i = A (i+1) then 1 - Real.tanh (g / ((M:ℝ)+1)) else 0) = rodClear M w g := by
      rw [rodClear, ← band_card hM hj, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => ite_eq_left (h i hi)
    rw [he, div_mul_cancel₀ _ hp]
    norm_num
  · rename_i h
    push Not at h
    obtain ⟨i,hi,hne⟩ := h
    rw [Finset.prod_eq_zero hi (ite_eq_right hne), mul_zero, zero_add]

end TFIMCKG.Unique
