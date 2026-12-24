module

public import TFIMCKG.NewResults.Charge.Rods

/-!
# Reserve openings after conditioning on remote rods

Appendix J.9.1 and J.9.4, L5365–5367 and L5409–5410. Under the
product reserve, an arbitrary event ignoring the trial rods preserves
their simultaneous opening probability. For two rods the uniform
lower bound is exp(−8g), even with coincident contacts.
-/

public section
namespace TFIMCKG
open scoped Classical

theorem reserveWeight_bondFloor {E : Type} [Fintype E] (J : E → ℝ) (e : E) :
    BondFloor (reserveWeight J) e (Real.tanh (J e)^2) := by
  intro A ha
  let flip (ω : E → Bool) := Function.update ω e (!ω e)
  have hi : Function.Involutive flip := by
    intro ω
    funext i
    by_cases h : i = e
    · subst i
      simp [flip]
    · simp [flip,Function.update_of_ne h]
  let p := Real.tanh (J e)^2
  have h : p * orderedMeasuredEventMass (reserveWeight J) (fun ω => A ω ∧ ¬ω e = true) =
      (1-p) * orderedMeasuredEventMass (reserveWeight J) (fun ω => A ω ∧ ω e = true) := by
    rw [orderedMeasuredEventMass, orderedMeasuredEventMass, Finset.mul_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (hi.toPerm flip) _ _ fun ω => ?_
    rw [show hi.toPerm flip ω = flip ω from rfl]
    have he : flip ω e = !ω e := Function.update_self _ _ _
    rw [show A (flip ω) ↔ A ω from ha ω _,he,Bool.not_eq_true',Bool.not_eq_true]
    by_cases hω : A ω ∧ ω e = false
    · rw [ite_eq_left hω,ite_eq_left hω]
      unfold reserveWeight
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
        ← Finset.mul_prod_erase Finset.univ (fun i => if flip ω i then Real.tanh (J i)^2
          else 1 - Real.tanh (J i)^2) (Finset.mem_univ e)]
      rw [he,hω.2]
      simp only [Bool.not_false,↓reduceIte,Bool.false_eq_true]
      rw [← mul_assoc,← mul_assoc,mul_comm p]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun i hi' => ?_)
      rw [show flip ω i = ω i from Function.update_of_ne (Finset.mem_erase.mp hi').1 _ _]
    · simp [hω]
  rw [orderedMeasuredEventMass_split _ A (fun ω => ω e = true)]
  dsimp only [p] at h
  exact le_of_eq (by linarith only [h])

theorem reserveWeight_temporalFloor {R E : Type} [Fintype R] [Fintype E] {g : ℝ}
    (hg : 0 < g) (M : ℕ) (J : E → ℝ) :
    TemporalFloor (R := R) (reserveWeight (graphFKCoupling M J g)) g := by
  intro r t
  have he := reserveWeight_bondFloor (graphFKCoupling M J g) (.inr (r,t))
  simp only [graphFKCoupling,tanh_trotterTemporalIsing (by positivity :
    0 < g/(↑(M+1:ℕ):ℝ)),sq,← Real.exp_add] at he
  convert he using 1
  congr 1
  ring

/-- Relative cost of completing any selected pair of rods. -/
theorem reserveWeight_pair {R E : Type} [Fintype R] [DecidableEq R] [Fintype E]
    [DecidableEq E] {g : ℝ} (hg : 0 < g) (M : ℕ) (J : E → ℝ) (a b : R)
    (A : (GraphFKEdge R E M → Bool) → Prop) (ha : offRods {a,b} A) :
    Real.exp (-8*g) * orderedMeasuredEventMass (reserveWeight (graphFKCoupling M J g)) A ≤
      orderedMeasuredEventMass (reserveWeight (graphFKCoupling M J g))
        (fun ω => A ω ∧ allVertical {a,b} ω) := by
  refine le_trans ?_ ((reserveWeight_temporalFloor hg M J).batch {a,b} A ha)
  refine mul_le_mul_of_nonneg_right ?_
    (orderedMeasuredEventMass_nonneg _ (reserveWeight_nonneg _) _)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have h : ({a,b} : Finset R).card ≤ 2 :=
    (Finset.card_insert_le a {b}).trans (by simp)
  have hr : (({a,b} : Finset R).card : ℝ) ≤ 2 := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right hr hg.le]

end TFIMCKG
