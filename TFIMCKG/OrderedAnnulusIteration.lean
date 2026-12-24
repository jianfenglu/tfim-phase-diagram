module
public import TFIMCKG.OrderedAnnulusDrift

/-! Iterating the stopped first-moment bound used for local
uniqueness. Good-frontier events need not be independent of the
cluster count, and their failures are paid exactly once. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedAnnulus_stopped_iteration {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (Y : ℕ → Ω → ℕ) (Good : ℕ → Ω → Prop) (p : ℝ) (hp : p ≤ 1)
    (Z : ℕ → ℝ) (hZ : ∀ j, Z j =
      ∑ x, if ∀ i < j, Good i x then w x * (Y j x:ℝ) else 0)
    (hStep : ∀ j, Z (j+1) ≤ (1-p)*Z j) (N : ℕ) :
    (∑ x, if 1 ≤ Y N x then w x else 0) ≤
      (∑ i ∈ Finset.range N, ∑ x, if ¬Good i x then w x else 0) +
        (1-p)^N * (∑ x, w x*(Y 0 x:ℝ)) := by
  classical
  have hIter (j : ℕ) : Z j ≤ (1-p)^j*Z 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ (1-p)*Z j := hStep j
        _ ≤ (1-p)*((1-p)^j*Z 0) := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp)
        _ = _ := by rw [pow_succ]; ring
  have hZ0 : Z 0 = ∑ x, w x*(Y 0 x:ℝ) := by rw [hZ]; simp
  have hUnion (x : Ω) :
      (if 1≤Y N x then w x else 0) ≤
        (∑ i ∈ Finset.range N, if ¬Good i x then w x else 0) +
          (if ∀ i < N, Good i x then w x*(Y N x:ℝ) else 0) := by
    let f (i : ℕ) : ℝ := if ¬Good i x then w x else 0
    have hf (i : ℕ) : 0 ≤ f i := by unfold f; split <;> simp_all [hw x]
    by_cases hAll : ∀ i < N, Good i x
    · rw [ite_eq_left hAll]
      apply le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => hf i)))
      by_cases hY : 1 ≤ Y N x
      · rw [ite_eq_left hY]
        exact le_mul_of_one_le_right (hw x) (by exact_mod_cast hY)
      · rw [ite_eq_right hY]
        exact mul_nonneg (hw x) (by positivity)
    · rw [ite_eq_right hAll,add_zero]
      push Not at hAll
      obtain ⟨i,hi,hi'⟩ := hAll
      have hPay : w x ≤ ∑ j ∈ Finset.range N, f j := by
        have he : f i = w x := by simp [f,hi']
        rw [← he]
        exact Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_range.mpr hi)
      change _ ≤ ∑ j ∈ Finset.range N,f j
      exact (show (if 1≤Y N x then w x else 0) ≤ w x by split <;> simp_all [hw x]).trans hPay
  have hA := Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun x _ => hUnion x)
  rw [Finset.sum_add_distrib,Finset.sum_comm,← hZ] at hA
  exact hA.trans (add_le_add (le_refl _) ((hIter N).trans_eq (by rw [hZ0])))

end TFIMCKG
