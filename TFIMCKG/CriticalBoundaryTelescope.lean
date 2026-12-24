module
public import TFIMCKG.FiniteFKAssociation
public import TFIMCKG.CriticalShellReduction

/-! Deterministic exterior-spin interpolation and its exact weighted
averaging. The analytic finite Ising one-bond estimate is an explicit
input to this module, not an assumed conclusion about criticality. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

private def criticalBoundaryInterpolate {V : Type*} (S : Finset V)
    (a b : V → Bool) (x : V) : Bool := if x ∈ S then b x else a x

/-- Telescope along the actual differing coordinates, paying a prescribed
local price only when that particular spin changes. -/
theorem criticalBoundary_telescope {V : Type*} [Fintype V]
    (F : (V → Bool) → ℝ) (c : V → ℝ)
    (ht : ∀ x (a b : V → Bool), a x = false → b x = true →
      (∀ y, y ≠ x → a y = b y) → F b - F a ≤ c x)
    (a b : V → Bool) (hab : a ≤ b) :
    F b - F a ≤ ∑ x : V, if a x = b x then 0 else c x := by
  classical
  have h (S : Finset V) :
      F (criticalBoundaryInterpolate S a b) - F a ≤
        ∑ x ∈ S, if a x = b x then 0 else c x := by
    induction S using Finset.induction_on with
    | empty =>
      have he : criticalBoundaryInterpolate (∅ : Finset V) a b = a :=
        funext fun z => by simp [criticalBoundaryInterpolate]
      simp [he]
    | @insert x S hx ih =>
      let A := criticalBoundaryInterpolate S a b
      let B := criticalBoundaryInterpolate (insert x S) a b
      have hA : A x = a x := by simp [A, criticalBoundaryInterpolate, hx]
      have hB : B x = b x := by simp [B, criticalBoundaryInterpolate]
      have hoff (z : V) (hz : z ≠ x) : A z = B z := by
        simp [A,B,criticalBoundaryInterpolate,hz]
      have hstep : F B - F A ≤ if a x = b x then 0 else c x := by
        split_ifs with hsame
        · have eqAB : A = B := funext (fun z => by
            by_cases he : z = x
            · subst z; exact hA.trans (hsame.trans hB.symm)
            · exact hoff z he)
          simp [eqAB]
        · have hm := hab x
          have hp : a x = false ∧ b x = true := by
            cases hh : a x <;> cases hj : b x
            · exact (hsame (hh.trans hj.symm)).elim
            · exact ⟨rfl,rfl⟩
            · rw [hh,hj] at hm
              exact ((by decide : ¬ true ≤ false) hm).elim
            · exact (hsame (hh.trans hj.symm)).elim
          exact ht x A B (hA.trans hp.1) (hB.trans hp.2) hoff
      rw [Finset.sum_insert hx]
      change F B - F a ≤ _
      change F A - F a ≤ _ at ih
      linarith
  have he : criticalBoundaryInterpolate Finset.univ a b = b :=
    funext fun z => by simp [criticalBoundaryInterpolate]
  simpa only [he] using h Finset.univ

/-- Expectation of the ordered telescope on a common coupling.
No probabilistic normalization or marginals are hidden in the weights. -/
theorem criticalBoundary_average_telescope {V Ω : Type*} [Fintype V] [Fintype Ω]
    (F : (V → Bool) → ℝ) (c : V → ℝ) (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o)
    (lo hi : Ω → V → Bool) (hh : ∀ o, lo o ≤ hi o)
    (ht : ∀ x (a b : V → Bool), a x = false → b x = true →
      (∀ y, y ≠ x → a y = b y) → F b - F a ≤ c x) :
    (∑ o, w o * (F (hi o) - F (lo o))) ≤
      ∑ x : V, c x * ∑ o, w o * (if lo o x = hi o x then 0 else 1) := by
  classical
  calc
    _ ≤ ∑ o, w o * ∑ x : V, (if lo o x = hi o x then 0 else c x) :=
      Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left
        (criticalBoundary_telescope F c ht (lo o) (hi o) (hh o)) (hw o))
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun o _ => ?_
      by_cases h : lo o x = hi o x <;> simp [h, mul_comm]

end TFIMCKG
