module

public import TFIMCKG.NewResults.Transfer.Basis
public import TFIMCKG.NewResults.Transfer.Open
public import TFIMCKG.NewResults.Transfer.Shift

/-!
# Normalized limits of finite transfer powers

The grid and transverse size are fixed throughout. No lower bound on
a component of the Perron vector is required beyond strict positivity.
-/

@[expose] public noncomputable section
namespace TFIMCKG
namespace TransferSpectrum

open Filter Matrix
open scoped Topology

variable {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ} (S : TransferSpectrum T)

theorem tendsto_power_div (x y : X) :
    Tendsto (fun n : ℕ => (T ^ n) x y / S.root ^ n) atTop (𝓝 (S.vec x * S.vec y)) := by
  have ht (i : X) :
      Tendsto (fun n : ℕ => S.mode i x * S.mode i y * S.ratio i ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := S.mode i x * S.mode i y)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (S.ratio_mem i).1 (S.ratio_mem i).2)
  have he (n : ℕ) : (T ^ n) x y / S.root ^ n =
      S.vec x * S.vec y + ∑ i, S.mode i x * S.mode i y * S.ratio i ^ n := by
    rw [S.power,mul_div_cancel_left₀ _ (pow_ne_zero _ S.root_pos.ne')]
  simp only [he]
  simpa only [Finset.sum_const_zero,add_zero] using
    (tendsto_const_nhds (x := S.vec x * S.vec y)).add
      (tendsto_finsetSum Finset.univ (fun i _ => ht i))

theorem tendsto_mulVec_div (v : X → ℝ) (x : X) :
    Tendsto (fun n : ℕ => ((T ^ n) *ᵥ v) x / S.root ^ n)
      atTop (𝓝 (S.vec x * (S.vec ⬝ᵥ v))) := by
  simp only [mulVec,dotProduct,Finset.mul_sum,Finset.sum_div]
  refine tendsto_finsetSum _ fun y _ => ?_
  simpa only [mul_div_right_comm,mul_assoc] using
    (S.tendsto_power_div x y).mul (tendsto_const_nhds (x := v y))

theorem vec_eq_of_diag {x y : X} (h : ∀ n : ℕ, (T ^ n) x x = (T ^ n) y y) :
    S.vec x = S.vec y := by
  have ht := S.tendsto_power_div x x
  simp only [h] at ht
  have he := tendsto_nhds_unique ht (S.tendsto_power_div y y)
  nlinarith only [he,S.vec_pos x,S.vec_pos y]

include S in
theorem transpose_eq : Tᵀ = T := by
  ext x y
  rw [transpose_apply,← pow_one T,S.power,S.power,mul_comm (S.vec y)]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (S.mode i y)]

theorem vec_mulVec (v : X → ℝ) :
    S.vec ⬝ᵥ T *ᵥ v = S.root * (S.vec ⬝ᵥ v) := by
  have he := vecMul_transpose T S.vec
  rw [S.transpose_eq,S.eigen] at he
  rw [dotProduct_mulVec,he,smul_dotProduct]
  rfl

theorem vec_power (v : X → ℝ) (n : ℕ) :
    S.vec ⬝ᵥ (T ^ n) *ᵥ v = S.root ^ n * (S.vec ⬝ᵥ v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← mulVec_mulVec,S.vec_mulVec,ih,pow_succ',mul_assoc]

theorem dot_pos [Nonempty X] {v : X → ℝ} (hv : ∀ i, 0 < v i) : 0 < S.vec ⬝ᵥ v :=
  Finset.sum_pos (fun i _ => mul_pos (S.vec_pos i) (hv i)) Finset.univ_nonempty

/-- A maximal one-step growth factor dominates the top eigenvalue.
Multiplying by the left Perron vector removes the auxiliary index. -/
theorem root_mul_le_of_growth (p : X) {v : X → ℝ} (hv : ∀ x, 0 < v x)
    (n : ℕ) (h : ∀ x, ((T ^ (n+1)) *ᵥ v) x * ((T ^ n) *ᵥ v) p ≤
      ((T ^ n) *ᵥ v) x * ((T ^ (n+1)) *ᵥ v) p) :
    S.root * ((T ^ n) *ᵥ v) p ≤ ((T ^ (n+1)) *ᵥ v) p := by
  have : Nonempty X := ⟨p⟩
  have he : (S.vec ⬝ᵥ (T ^ (n+1)) *ᵥ v) * ((T ^ n) *ᵥ v) p ≤
      (S.vec ⬝ᵥ (T ^ n) *ᵥ v) * ((T ^ (n+1)) *ᵥ v) p := by
    simp only [dotProduct,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (mul_assoc _ _ _).le.trans ((mul_le_mul_of_nonneg_left (h i)
      (S.vec_pos i).le).trans_eq (mul_assoc _ _ _).symm)
  rw [S.vec_power,S.vec_power,pow_succ, mul_right_comm (S.root ^ n),mul_assoc] at he
  exact (mul_le_mul_iff_right₀ (mul_pos (pow_pos S.root_pos n) (S.dot_pos hv))).mp he

/-- The normalized interaction of a distinguished pin with a free end is
at most its limit (L5607), with no uniform estimate on the pin mass. -/
theorem mulVec_le_of_growth (p : X) {v : X → ℝ} (hv : ∀ x, 0 < v x)
    (h : ∀ n : ℕ, ∀ x, ((T ^ (n+1)) *ᵥ v) x * ((T ^ n) *ᵥ v) p ≤
      ((T ^ n) *ᵥ v) x * ((T ^ (n+1)) *ᵥ v) p) (n : ℕ) :
    ((T ^ n) *ᵥ v) p ≤ S.root ^ n * (S.vec p * (S.vec ⬝ᵥ v)) := by
  have hm : Monotone (fun n : ℕ => ((T ^ n) *ᵥ v) p / S.root ^ n) := by
    refine monotone_nat_of_le_succ fun k => ?_
    rw [div_le_div_iff₀ (pow_pos S.root_pos _) (pow_pos S.root_pos _),pow_succ,
      mul_comm (S.root ^ k),← mul_assoc,mul_comm _ S.root]
    exact mul_le_mul_of_nonneg_right (S.root_mul_le_of_growth p hv k (h k))
      (pow_pos S.root_pos _).le
  rw [mul_comm,← div_le_iff₀ (pow_pos S.root_pos n)]
  exact ge_of_tendsto (S.tendsto_mulVec_div v p)
    (Filter.eventually_atTop.2 ⟨n, fun m hnm => hm hnm⟩)

theorem bilinear (v u : X → ℝ) (n : ℕ) :
    v ⬝ᵥ (T ^ n) *ᵥ u = S.root ^ n *
      ((S.vec ⬝ᵥ v) * (S.vec ⬝ᵥ u) +
        ∑ i, (S.mode i ⬝ᵥ v) * (S.mode i ⬝ᵥ u) * S.ratio i ^ n) := by
  have hl (x : X) : ((T ^ n) *ᵥ u) x = S.root ^ n *
      (S.vec x * (S.vec ⬝ᵥ u) + ∑ i, S.mode i x * (S.mode i ⬝ᵥ u) * S.ratio i ^ n) := by
    simp only [mulVec,dotProduct,S.power,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,
      Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [dotProduct]
  simp only [hl,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  congr 1
  · conv_rhs => rw [dotProduct,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [dotProduct,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem root_mul_sq_le (v : X → ℝ) (n : ℕ) :
    S.root ^ n * (S.vec ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ (T ^ n) *ᵥ v := by
  rw [S.bilinear,sq]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (pow_pos S.root_pos _).le
  exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_self_nonneg _)
    (pow_nonneg (S.ratio_mem i).1 _)

end TransferSpectrum

end TFIMCKG
