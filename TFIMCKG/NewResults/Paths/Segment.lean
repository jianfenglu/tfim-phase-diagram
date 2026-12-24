module

public import TFIMCKG.NewResults.Schatten.Word
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite-mesh signed functional of L5809–5817. A record is an m-tuple
of independent segment histories in multiplication order. Tests are
matrices that can depend arbitrarily on both endpoints of the word. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α] {m : ℕ}

def signedMeshTest (X : Matrix n n ℂ) (J : α → Matrix n n ℂ)
    (f : (Fin m → α) → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ w : Fin m → α, f w ⊙ signedSegmentProduct X (List.ofFn (J ∘ w))

omit [DecidableEq n] in
theorem gaussianVectorize_hadamard_le (F A : Matrix n n ℂ) {c : ℝ}
    (hc : 0 ≤ c) (hF : ∀ y x, ‖F y x‖ ≤ c) :
    ‖gaussianVectorizeEquiv n (F ⊙ A)‖ ≤ c * ‖gaussianVectorizeEquiv n A‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, gaussianVectorize_norm_sq, gaussianVectorize_norm_sq]
  simp only [gaussianHSNormSq, Finset.mul_sum, Matrix.hadamard_apply, norm_mul, mul_pow]
  exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF y x) 2) (sq_nonneg _)

theorem signedSegment_sum_norm (J : α → Matrix n n ℂ) (m : ℕ) :
    (∑ w : Fin m → α, ((List.ofFn (J ∘ w)).map (‖·‖)).prod) = (∑ a, ‖J a‖)^m := by
  simp only [List.map_ofFn, Function.comp_def, Fin.prod_ofFn]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (fun _ : Fin m => fun a => ‖J a‖)).symm

/-- L.5 for finite records with a given one-segment variation. -/
theorem signedMeshTest_le (hm : 0 < m) (X : Matrix n n ℂ) (J : α → Matrix n n ℂ)
    (f : (Fin m → α) → Matrix n n ℂ) (hf : ∀ w y x, ‖f w y x‖ ≤ 1)
    {M : ℝ} (hx : schattenEven m X ≤ M) :
    ‖gaussianVectorizeEquiv n (signedMeshTest X J f)‖ ≤ M^m * (∑ a, ‖J a‖)^m := by
  rw [signedMeshTest, map_sum, ← signedSegment_sum_norm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  have h := gaussianVectorize_hadamard_le (f w) (signedSegmentProduct X (List.ofFn (J ∘ w)))
    zero_le_one (hf w)
  rw [one_mul] at h
  exact h.trans (signedSegmentProduct_le hm X _ (by simp) hx)

/-- L.6 before absorbing the finite variation and root costs. -/
theorem signedMeshTest_difference (hm : 0 < m) (X Y : Matrix n n ℂ) (J : α → Matrix n n ℂ)
    (f : (Fin m → α) → Matrix n n ℂ) (hf : ∀ w y x, ‖f w y x‖ ≤ 1)
    {E M : ℝ} (hx : schattenEven m X ≤ M)
    (hy : schattenEven m Y ≤ M) (hd : schattenEven m (X-Y) ≤ E) :
    ‖gaussianVectorizeEquiv n (signedMeshTest X J f - signedMeshTest Y J f)‖ ≤
      (m : ℝ) * (E * M^(m-1) * (∑ a, ‖J a‖)^m) := by
  rw [signedMeshTest, signedMeshTest, ← Finset.sum_sub_distrib, map_sum,
    ← signedSegment_sum_norm, Finset.mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  let W := List.ofFn (J ∘ w)
  have e (F A B : Matrix n n ℂ) : F ⊙ A - F ⊙ B = F ⊙ (A-B) := by
    ext y x
    simp [mul_sub]
  rw [e]
  have h := gaussianVectorize_hadamard_le (f w) (signedSegmentProduct X W - signedSegmentProduct Y W)
    zero_le_one (hf w)
  rw [one_mul] at h
  exact h.trans (signedSegmentProduct_difference hm X Y W (by simp [W]) hx hy hd)

end TFIMCKG
