module

public import TFIMCKG.NewResults.Transfer.Basis
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-! # Finite Perron decomposition of a transfer matrix

Appendix I.1 (p. 107, L4526–4531) and K.3.2 (pp. 148–149, L5593–5607).
For a real positive semidefinite transfer matrix with strictly positive
entries, taking absolute values strictly increases the quadratic form of
any vector of mixed sign. This forces the top eigenspace to be simple.
-/

public section

namespace TFIMCKG

open scoped Matrix MatrixOrder

variable {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}

private theorem transfer_form_le (hT : T.IsHermitian) {r : ℝ}
    (hr : ∀ i, hT.eigenvalues i ≤ r) (v : X → ℝ) :
    v ⬝ᵥ (T *ᵥ v) ≤ r * (v ⬝ᵥ v) := by
  have h : T ≤ algebraMap ℝ (Matrix X X ℝ) r := by
    refine le_algebraMap_of_spectrum_le ?_ hT.isSelfAdjoint
    rw [hT.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hr i
  rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff] at h
  have hv := h.dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hv
  exact hv

omit [DecidableEq X] in
private theorem transfer_form_lt_abs (hp : ∀ i j, 0 < T i j) {v : X → ℝ}
    {i j : X} (hij : v i * v j < 0) :
    v ⬝ᵥ (T *ᵥ v) < |v| ⬝ᵥ (T *ᵥ |v|) := by
  have hle (x y : X) : v x * (T x y * v y) ≤ |v x| * (T x y * |v y|) := by
    rw [mul_left_comm, mul_left_comm |v x|, ← abs_mul]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (hp x y).le
  simp only [Matrix.mulVec, dotProduct, Pi.abs_apply, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun x _ => Finset.sum_le_sum fun y _ => hle x y)
    ⟨i, Finset.mem_univ _, Finset.sum_lt_sum (fun y _ => hle i y) ⟨j, Finset.mem_univ _, ?_⟩⟩
  rw [mul_left_comm, mul_left_comm |v i|, ← abs_mul]
  exact mul_lt_mul_of_pos_left (hij.trans_le (abs_nonneg _)) (hp i j)

/-- A top eigenvector can be oriented so every coordinate is positive. -/
private theorem transfer_top_orient (hT : T.IsHermitian) (hp : ∀ i j, 0 < T i j)
    {r : ℝ} (hr : ∀ i, hT.eigenvalues i ≤ r) {v : X → ℝ}
    (hv : v ≠ 0) (he : T *ᵥ v = r • v) :
    ∃ w : X → ℝ, (w = v ∨ w = -v) ∧ (∀ i, 0 < w i) ∧ 0 < r ∧ T *ᵥ w = r • w := by
  have hsign (i j : X) : 0 ≤ v i * v j := by
    by_contra! h
    have hlt := (transfer_form_lt_abs hp h).trans_le (transfer_form_le hT hr |v|)
    rw [he, dotProduct_smul, smul_eq_mul] at hlt
    have hsq : |v| ⬝ᵥ |v| = v ⬝ᵥ v := by
      simp only [dotProduct, Pi.abs_apply, ← sq, sq_abs]
    exact (lt_irrefl _) (hsq ▸ hlt)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨w, hw, hn, hi⟩ : ∃ w : X → ℝ,
      (w = v ∨ w = -v) ∧ (∀ j, 0 ≤ w j) ∧ 0 < w i := by
    change v i ≠ 0 at hi
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨-v, Or.inr rfl, fun j => neg_nonneg.mpr
        (nonpos_of_mul_nonneg_right (hsign i j) h), neg_pos.mpr h⟩
    · exact ⟨v, Or.inl rfl, fun j => nonneg_of_mul_nonneg_right (hsign i j) h, h⟩
  have hwe : T *ᵥ w = r • w := by
    rcases hw with rfl | rfl
    · exact he
    · rw [Matrix.mulVec_neg, he, smul_neg]
  have hpos (x : X) : 0 < r * w x := by
    change 0 < (r • w) x
    rw [← hwe]
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hp x y).le (hn y))
      ⟨i, Finset.mem_univ _, mul_pos (hp x i) hi⟩
  have hrp := pos_of_mul_pos_left (hpos i) hi.le
  exact ⟨w, hw, fun x => pos_of_mul_pos_right (hpos x) hrp.le, hrp, hwe⟩

private theorem transfer_top_simple (hT : T.IsHermitian) (hp : ∀ i j, 0 < T i j)
    (p : X) (hmax : ∀ i, hT.eigenvalues i ≤ hT.eigenvalues p) :
    ∃ w : X → ℝ, 0 < hT.eigenvalues p ∧ (∀ i, 0 < w i) ∧ (∑ i, w i ^ 2) = 1 ∧
      T *ᵥ w = hT.eigenvalues p • w ∧
      (∀ x y, hT.eigenvectorUnitary x p * hT.eigenvectorUnitary y p = w x * w y) ∧
      ∀ i, i ≠ p → hT.eigenvalues i < hT.eigenvalues p := by
  let v (i : X) : X → ℝ := hT.eigenvectorBasis i
  have hdot (i j : X) : v j ⬝ᵥ v i = if i = j then 1 else 0 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      hT.eigenvectorBasis.inner_eq_ite i j
  have hv (i : X) : v i ≠ 0 := by
    intro h
    have h0 := hdot i i
    rw [h, zero_dotProduct, ite_eq_left rfl] at h0
    exact zero_ne_one h0
  obtain ⟨w, hw, hwpos, hr, he⟩ :=
    transfer_top_orient hT hp hmax (hv p) (hT.mulVec_eigenvectorBasis p)
  have hprod (x y : X) : v p x * v p y = w x * w y := by
    rcases hw with h | h
    · rw [h]
    · rw [h, Pi.neg_apply, Pi.neg_apply, neg_mul_neg]
  refine ⟨w, hr, hwpos, ?_, he, hprod, ?_⟩
  · simpa only [dotProduct, hprod, sq] using (hdot p p).trans (ite_eq_left rfl)
  intro i hi
  refine lt_of_le_of_ne (hmax i) fun heq => ?_
  have hei : T *ᵥ v i = hT.eigenvalues p • v i := by
    rw [← heq]
    exact hT.mulVec_eigenvectorBasis i
  obtain ⟨z, hz, hzpos, _, _⟩ := transfer_top_orient hT hp hmax (hv i) hei
  have horth : v p ⬝ᵥ v i = 0 := (hdot i p).trans (ite_eq_right hi)
  have hzero : w ⬝ᵥ z = 0 := by
    rcases hw with h | h <;> rcases hz with k | k <;>
      rw [h, k] <;> simp only [neg_dotProduct, dotProduct_neg, horth, neg_zero]
  have hpos : 0 < w ⬝ᵥ z :=
    Finset.sum_pos (fun x _ => mul_pos (hwpos x) (hzpos x)) ⟨p, Finset.mem_univ _⟩
  exact hpos.ne' hzero

private theorem transfer_pow_diagonal (hT : T.IsHermitian) (n : ℕ) :
    T ^ n = (hT.eigenvectorUnitary : Matrix X X ℝ) * Matrix.diagonal (hT.eigenvalues ^ n) *
      star (hT.eigenvectorUnitary : Matrix X X ℝ) := by
  conv_lhs =>
    rw [hT.spectral_theorem, ← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply]
  rfl

private theorem transfer_pow_apply (hT : T.IsHermitian) (n : ℕ) (x y : X) :
    (T ^ n) x y =
      ∑ i, hT.eigenvectorUnitary x i * hT.eigenvectorUnitary y i * hT.eigenvalues i ^ n := by
  rw [transfer_pow_diagonal hT, Matrix.mul_apply, Matrix.star_eq_conjTranspose]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial, Pi.pow_apply, mul_right_comm]

private theorem transfer_trace_pow (hT : T.IsHermitian) (n : ℕ) :
    (T ^ n).trace = ∑ i, hT.eigenvalues i ^ n := by
  rw [transfer_pow_diagonal hT, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, Matrix.trace_diagonal]
  rfl

/-- Remove the maximal index from a weighted moment and divide the remaining
eigenvalues by the maximal eigenvalue. The removed term must vanish even
when the moment has degree zero. -/
private theorem transfer_sum_split (p : X) (d a b : X → ℝ) (n : ℕ) (hd : 0 < d p)
    (hz : b p = 0) (hb : ∀ i, i ≠ p → b i = a i * (d i / d p) ^ n) :
    (∑ i, a i * d i ^ n) = d p ^ n * (a p + ∑ i, b i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ b (Finset.mem_univ p), hz, zero_add, mul_add,
    Finset.mul_sum, mul_comm (a p), add_right_inj]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hb i (Finset.mem_erase.mp hi).1, mul_left_comm (d p ^ n), ← mul_pow,
    mul_div_cancel₀ _ hd.ne']

/-- A finite positive semidefinite transfer with strictly positive entries has a
positive unit Perron vector. All remaining eigenvalue ratios lie in `[0, 1)`. -/
theorem exists_transferSpectrum [Nonempty X] (hT : T.PosSemidef)
    (hp : ∀ i j, 0 < T i j) : Nonempty (TransferSpectrum T) := by
  let h := hT.isHermitian
  let d := h.eigenvalues
  obtain ⟨p, _, hmax⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  obtain ⟨w, hr, hw, hu, he, hprod, hs⟩ :=
    transfer_top_simple h hp p (fun i => hmax i (Finset.mem_univ i))
  let ratio (i : X) := if i = p then 0 else d i / d p
  let mode (i x : X) := if i = p then 0 else h.eigenvectorUnitary x i
  refine ⟨⟨d p, w, ratio, mode, hr, hw, hu, he, ?_, ?_, ?_⟩⟩
  · intro i
    by_cases hi : i = p
    · simp only [ratio, ite_eq_left hi]
      exact ⟨le_rfl, zero_lt_one⟩
    · simp only [ratio, ite_eq_right hi]
      exact ⟨div_nonneg (hT.eigenvalues_nonneg i) hr.le, (div_lt_one hr).mpr (hs i hi)⟩
  · intro n x y
    rw [transfer_pow_apply h, ← hprod x y]
    refine transfer_sum_split p d (fun i => h.eigenvectorUnitary x i * h.eigenvectorUnitary y i)
      (fun i => mode i x * mode i y * ratio i ^ n) n hr ?_ ?_
    · simp [mode]
    · intro i hi
      simp only [mode, ratio, ite_eq_right hi]
  · intro n hn
    rw [transfer_trace_pow h]
    have hsplit := transfer_sum_split p d (fun _ => 1) (fun i => ratio i ^ n) n hr
      (by simp [ratio, zero_pow (Nat.ne_of_gt hn)])
      (fun i hi => by simp only [ratio, ite_eq_right hi, one_mul])
    simpa only [one_mul] using hsplit

end TFIMCKG
