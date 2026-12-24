module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Bounded-overlap sweep argument from Proposition 5.4, equation (14).
The local contractions and single-step loss bounds are explicit hypotheses. -/

@[expose] public noncomputable section

open scoped BigOperators InnerProductSpace
namespace TFIMCKG

/-- If the square-root local energies and the local updates cost at most
the square root of the norm loss at that step, then the final local
energy norm costs only losses at that step and later overlapping steps. -/
theorem critical_sweep_local_norm_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q r : ℕ → V →ₗ[ℝ] V) (y : ℕ → V) (loss : ℕ → ℝ)
    (meets : ℕ → ℕ → Prop) [DecidableRel meets]
    (hq : ∀ j v, ‖q j v‖ ≤ ‖v‖) (hr : ∀ j v, ‖r j v‖ ≤ ‖v‖)
    (hself : ∀ j v, r j (q j v) = q j (r j v))
    (hsep : ∀ i j, i < j → ¬meets i j → ∀ v, r i (q j v) = q j (r i v))
    (hy : ∀ j, y (j+1) = q j (y j))
    (hsrc : ∀ j, ‖r j (y j)‖ ≤ Real.sqrt (loss j))
    (hstep : ∀ j, ‖q j (y j) - y j‖ ≤ Real.sqrt (loss j))
    {i n : ℕ} (hin : i < n) :
    ‖r i (y n)‖ ≤ ∑ j ∈ Finset.range n,
      if i ≤ j ∧ (j = i ∨ meets i j) then Real.sqrt (loss j) else 0 := by
  let w (j : ℕ) := if i ≤ j ∧ (j = i ∨ meets i j) then Real.sqrt (loss j) else 0
  change ‖r i (y n)‖ ≤ ∑ j ∈ Finset.range n, w j
  induction n with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_range_succ, hy]
    by_cases hik : i = k
    · subst k
      rw [hself]
      apply (hq i _).trans ((hsrc i).trans ?_)
      have hzero : (∑ j ∈ Finset.range i, w j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [w, not_le.mpr (Finset.mem_range.mp hj)]
      simp [hzero, w]
    · have hik' : i < k := by omega
      have hprior := ih hik'
      by_cases h : meets i k
      · have hdecomp : r i (q k (y k)) = r i (y k) + r i (q k (y k) - y k) := by
          rw [map_sub]
          abel
        rw [hdecomp]
        apply (norm_add_le _ _).trans
        exact add_le_add hprior ((hr i _).trans (by simpa [w, hik'.le, h] using hstep k))
      · rw [hsep i k hik' h]
        simpa [w, Ne.symm hik, h] using (hq k (r i (y k))).trans hprior

/-- The row-and-column counting step of the soft detectability bound:
a loss appears in at most `d` final estimates, each of which uses at most
`d` losses. No ambient Hilbert-space dimension enters. -/
theorem critical_sweep_squared_overlap_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ι) (a b : ι → ℝ) (d : ℕ)
    (ha : ∀ i, 0 ≤ a i)
    (hmajor : ∀ i, a i ≤ ∑ j ∈ S i, b j)
    (hrow : ∀ i, (S i).card ≤ d)
    (hcol : ∀ j, (Finset.univ.filter fun i => j ∈ S i).card ≤ d) :
    (∑ i, (a i)^2) ≤ (d : ℝ)^2 * ∑ j, (b j)^2 := by
  classical
  have hpoint (i : ι) : (a i)^2 ≤ (d : ℝ) * ∑ j ∈ S i, (b j)^2 := by
    calc
      _ ≤ (∑ j ∈ S i, b j)^2 := pow_le_pow_left₀ (ha i) (hmajor i) 2
      _ ≤ ((S i).card : ℝ) * ∑ j ∈ S i, (b j)^2 := by
        convert Finset.sum_mul_sq_le_sq_mul_sq (S i) (fun _ => (1 : ℝ)) b using 1 <;> simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hrow i)
        (Finset.sum_nonneg fun j _ => sq_nonneg (b j))
  have hsum : (∑ i, ∑ j ∈ S i, (b j)^2) ≤ (d : ℝ) * ∑ j, (b j)^2 := by
    have hrowEq (i : ι) : (∑ j ∈ S i, (b j)^2) =
        ∑ j, if j ∈ S i then (b j)^2 else 0 := by
      rw [← Finset.sum_filter]
      simp
    simp_rw [hrowEq]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcol j) (sq_nonneg _)
  calc
    _ ≤ ∑ i, (d : ℝ) * ∑ j ∈ S i, (b j)^2 := Finset.sum_le_sum fun i _ => hpoint i
    _ = (d : ℝ) * (∑ i, ∑ j ∈ S i, (b j)^2) := (Finset.mul_sum _ _ _).symm
    _ ≤ (d : ℝ) * ((d : ℝ) * ∑ j, (b j)^2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- Sweep estimate with the exact telescoping squared norm loss. The input
`r j` is the square root of the block energy and `q j` is its update. The
two single-step inequalities are deliberately kept separate from the
bounded-overlap argument. -/
theorem critical_soft_detectability_of_norm_bounds
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q r : ℕ → V →ₗ[ℝ] V) (y : ℕ → V)
    (meets : ℕ → ℕ → Prop) [DecidableRel meets] (n d : ℕ)
    (hq : ∀ j v, ‖q j v‖ ≤ ‖v‖) (hr : ∀ j v, ‖r j v‖ ≤ ‖v‖)
    (hself : ∀ j v, r j (q j v) = q j (r j v))
    (hsep : ∀ i j, i < j → ¬meets i j → ∀ v, r i (q j v) = q j (r i v))
    (hy : ∀ j, y (j+1) = q j (y j))
    (hsrc : ∀ j, ‖r j (y j)‖ ≤ Real.sqrt (‖y j‖^2 - ‖y (j+1)‖^2))
    (hstep : ∀ j, ‖q j (y j) - y j‖ ≤ Real.sqrt (‖y j‖^2 - ‖y (j+1)‖^2))
    (hrow : ∀ i : Fin n, (Finset.univ.filter
      (fun j : Fin n => i ≤ j ∧ (j = i ∨ meets i j))).card ≤ d)
    (hcol : ∀ j : Fin n, (Finset.univ.filter
      (fun i : Fin n => i ≤ j ∧ (j = i ∨ meets i j))).card ≤ d) :
    (∑ i ∈ Finset.range n, ‖r i (y n)‖^2) ≤
      (d : ℝ)^2 * (‖y 0‖^2 - ‖y n‖^2) := by
  classical
  let loss (j : ℕ) := ‖y j‖^2 - ‖y (j+1)‖^2
  let S (i : Fin n) := Finset.univ.filter (fun j : Fin n => i ≤ j ∧ (j = i ∨ meets i j))
  have hl (j : ℕ) : 0 ≤ loss j := by
    dsimp [loss]
    rw [hy]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hq j _) 2)
  have hpoint (i : Fin n) : ‖r (i : ℕ) (y n)‖ ≤ ∑ j ∈ S i, Real.sqrt (loss j) := by
    rw [Finset.sum_filter]
    have h := critical_sweep_local_norm_le q r y loss meets hq hr hself hsep hy hsrc hstep i.isLt
    rw [← Fin.sum_univ_eq_sum_range] at h
    simpa only [S, Fin.le_def, Fin.ext_iff] using h
  have hS (j : Fin n) : (Finset.univ.filter (fun i : Fin n => j ∈ S i)).card ≤ d := by
    simpa [S] using hcol j
  have h := critical_sweep_squared_overlap_bound S (fun i => ‖r (i : ℕ) (y n)‖)
    (fun j => Real.sqrt (loss j)) d (fun _ => norm_nonneg _) hpoint hrow hS
  simp_rw [Real.sq_sqrt (hl _)] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => ‖r j (y n)‖^2) n, Fin.sum_univ_eq_sum_range loss n] at h
  dsimp [loss] at h
  rwa [Finset.sum_range_sub' (fun j => ‖y j‖^2) n] at h

/-- Single-step norm loss for a positive update admitting a contractive
self-adjoint square root, and for the square root of its complementary
energy. These are the two local inequalities used in (14). -/
theorem critical_soft_step_of_square_roots
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (q r s : V →ₗ[ℝ] V)
    (hr : r.IsSymmetric) (hs : s.IsSymmetric)
    (hr2 : ∀ v, r (r v) = v - q v) (hs2 : ∀ v, s (s v) = q v)
    (hsc : ∀ v, ‖s v‖ ≤ ‖v‖) (v : V) :
    ‖r v‖ ≤ Real.sqrt (‖v‖^2 - ‖q v‖^2) ∧
    ‖q v - v‖ ≤ Real.sqrt (‖v‖^2 - ‖q v‖^2) := by
  have hsp : ‖s v‖^2 = ⟪v, q v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hs v (s v), hs2]
  have hqp : ‖q v‖^2 ≤ ⟪v, q v⟫_ℝ := by
    rw [← hsp, ← hs2]
    exact pow_le_pow_left₀ (norm_nonneg _) (hsc (s v)) _
  have hrr : ‖r v‖^2 = ‖v‖^2 - ⟪v, q v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hr v (r v), hr2, inner_sub_right,
      real_inner_self_eq_norm_sq]
  constructor
  · exact Real.le_sqrt_of_sq_le (by linarith)
  · apply Real.le_sqrt_of_sq_le
    rw [norm_sub_sq_real, ← real_inner_comm (q v) v]
    linarith

end TFIMCKG
