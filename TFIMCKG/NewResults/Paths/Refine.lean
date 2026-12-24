module

public import TFIMCKG.NewResults.Paths.Segment
import Mathlib.Algebra.BigOperators.Ring.List

/-! Finite sums in the signed path functional. No positivity or commutation
is assumed at a segment seam. Each record is forgotten independently. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator

variable {n α β : Type*} [Fintype n] [DecidableEq n] [Fintype α] [Fintype β] {m : ℕ}

theorem signedSegmentProduct_sum (X : Matrix n n ℂ) (J : Fin m → α → Matrix n n ℂ) :
    (∑ w : Fin m → α, signedSegmentProduct X (List.ofFn fun i => J i (w i))) =
      signedSegmentProduct X (List.ofFn fun i => ∑ a, J i a) := by
  induction m with
  | zero => simp [signedSegmentProduct]
  | succ m ih =>
    let e : α × (Fin m → α) ≃ (Fin (m+1) → α) := Fin.consEquiv (fun _ => α)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    have head (A : Matrix n n ℂ) (l : List (Matrix n n ℂ)) :
        signedSegmentProduct X (A :: l) = X * A * signedSegmentProduct X l := rfl
    simp only [head, ← Finset.mul_sum, ih (fun i => J i.succ), ← Finset.sum_mul]

omit [Fintype β] in
/-- Group each record by the data still visible after applying π. -/
theorem signedSegmentProduct_fiber [DecidableEq β] (X : Matrix n n ℂ) (J : α → Matrix n n ℂ)
    (π : α → β) (v : Fin m → β) :
    (∑ w : Fin m → α with π ∘ w = v, signedSegmentProduct X (List.ofFn (J ∘ w))) =
      signedSegmentProduct X (List.ofFn fun i => ∑ a with π a = v i, J a) := by
  simp only [Finset.sum_filter]
  rw [← signedSegmentProduct_sum X (fun i a => if π a = v i then J a else 0)]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : π ∘ w = v
  · rw [ite_eq_left h]
    simp only [← h, Function.comp_apply, ite_true]
    rfl
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    change π (w i) ≠ v i at hi
    symm
    apply List.prod_eq_zero
    rw [List.map_ofFn, List.mem_ofFn]
    exact ⟨i, by simp [hi]⟩

theorem signedMeshTest_refine [DecidableEq β] (X : Matrix n n ℂ) (J : α → Matrix n n ℂ)
    (π : α → β) (f : (Fin m → β) → Matrix n n ℂ) :
    signedMeshTest X J (fun w => f (π ∘ w)) =
      signedMeshTest X (fun b => ∑ a with π a = b, J a) f := by
  unfold signedMeshTest
  rw [← Finset.sum_fiberwise Finset.univ (fun w : Fin m → α => π ∘ w)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h := signedSegmentProduct_fiber X J π v
  simp only [Function.comp_def] at h ⊢
  rw [← h]
  ext y x
  simp only [Matrix.sum_apply, Matrix.hadamard_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(Finset.mem_filter.mp hw).2]

theorem signedMeshTest_constant (X : Matrix n n ℂ) (J : α → Matrix n n ℂ)
    (F : Matrix n n ℂ) :
    signedMeshTest X J (m := m) (fun _ => F) = F ⊙ ((X * ∑ a, J a)^m) := by
  have h : (∑ w : Fin m → α, signedSegmentProduct X (List.ofFn (J ∘ w))) =
      (X * ∑ a, J a)^m := by
    rw [show (∑ w : Fin m → α, signedSegmentProduct X (List.ofFn (J ∘ w))) =
        signedSegmentProduct X (List.ofFn fun _ : Fin m => ∑ a, J a) from
        signedSegmentProduct_sum X (fun _ => J)]
    simp [signedSegmentProduct, List.ofFn_const]
  rw [← h]
  ext y x
  simp [signedMeshTest, Matrix.sum_apply, Finset.mul_sum]

theorem signedMeshTest_total (X : Matrix n n ℂ) (J : α → Matrix n n ℂ) :
    signedMeshTest X J (m := m) (fun _ => Matrix.of fun _ _ => 1) = (X * ∑ a, J a)^m := by
  rw [signedMeshTest_constant]
  ext
  simp

end TFIMCKG
