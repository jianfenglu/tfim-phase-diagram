module

public import TFIMCKG.NewResults.Flags.Moments
public import TFIMCKG.NewResults.Charge.Rods

/-!
# The joint law of complete rods

Appendix J.3.3, p. 124, L5012–5015. With the repository convention of
`M+1` slots, the law of the reserve flags is independent of the mesh size
and the horizontal couplings. No information about parity edges is tested.
-/

@[expose] public section
namespace TFIMCKG

variable {R E : Type} {M : ℕ}

/-- A site is flagged when the reserve opens every vertical edge there. -/
def fullRodFlags (ω : GraphFKEdge R E M → Bool) : R → Bool :=
  fun x => decide (∀ t, ω (.inr (x,t)) = true)

@[simp] theorem fullRodFlags_eq_true (ω : GraphFKEdge R E M → Bool) (x : R) :
    fullRodFlags ω x = true ↔ ∀ t, ω (.inr (x,t)) = true :=
  decide_eq_true_iff

theorem fullRodFlags_allValue (ω : GraphFKEdge R E M → Bool) (S : Finset R) :
    orderedFKAllValue S true (fullRodFlags ω) ↔ allVertical S ω := by
  simp only [orderedFKAllValue, fullRodFlags_eq_true, allVertical]

variable [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E] {g : ℝ}

private theorem fullRodFlags_moment (hg : 0 < g) (M : ℕ) (J : E → ℝ) (S : Finset R) :
    orderedMeasuredEventMass (reserveWeight (graphFKCoupling M J g))
      (fun ω => orderedFKAllValue S true (fullRodFlags ω)) =
      ∏ _i ∈ S, bernoulliBitMass (Real.exp (-4*g)) true := by
  simp only [fullRodFlags_allValue, reserveWeight_vertical hg, Finset.prod_const,
    bernoulliBitMass, ite_true, ← Real.exp_nat_mul]
  rw [mul_comm (S.card : ℝ)]

/-- The mass of every flag pattern, including both open and closed sites. -/
theorem reserveWeight_fullRodFlags_eq (hg : 0 < g) (M : ℕ) (J : E → ℝ) (z : R → Bool) :
    orderedMeasuredEventMass (reserveWeight (graphFKCoupling M J g))
      (fun ω => fullRodFlags ω = z) =
      bernoulliProductMass (fun _ => Real.exp (-4*g)) z :=
  flag_mass_eq_bernoulliProductMass _ _ _ true (fullRodFlags_moment hg M J) z

/-- The complete-rod indicators have the independent Bernoulli law. -/
theorem reserveWeight_fullRodFlags (hg : 0 < g) (M : ℕ) (J : E → ℝ) (F : (R → Bool) → ℝ) :
    (∑ ω, reserveWeight (graphFKCoupling M J g) ω * F (fullRodFlags ω)) =
      ∑ z, bernoulliProductMass (fun _ => Real.exp (-4*g)) z * F z :=
  sum_flag_eq_bernoulliProductMass _ _ _ true (fullRodFlags_moment hg M J) F

end TFIMCKG
