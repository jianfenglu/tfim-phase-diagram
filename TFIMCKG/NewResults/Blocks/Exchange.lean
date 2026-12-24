module

public import TFIMCKG.NewResults.Blocks.Cost

/-!
# Cross ratio from a direct exchange

The terminal blocks of Appendix K.4.2 need only a fixed cost per cut.
If interchanging the coordinates in one core in two copies changes the
product of weights by at most D, summation gives the same bound for
the ratio of core marginals, uniformly in the exterior configuration.
-/

public section
namespace TFIMCKG

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
variable {S U V : Finset I} {w : (I → Y) → ℝ} {D : ℝ}

theorem blockCross_of_exchange (hU : U ⊆ S) (hd : Disjoint U V)
    (hw : ∀ x y, w x * w y ≤ D * w (U.piecewise y x) * w (U.piecewise x y)) :
    BlockCross w S U V D := by
  intro η H a a' b b'
  let R (x : I → Y) := S.piecewise x η
  let W (α : ↥U → Y) (β : ↥V → Y) (z : I → Y) :=
    if U.restrict z = α ∧ V.restrict z = β then w (R z) else 0
  change (∑ x, W a b' x) * (∑ y, W a' b y) ≤
    D * (∑ y, W a b y) * (∑ x, W a' b' x)
  rw [mul_assoc D, mul_comm (∑ y, W a b y), Finset.sum_mul_sum,Finset.sum_mul_sum,
    ← sum_blockExchange U (fun x y => W a' b' x * W a b y), Finset.mul_sum]
  have hu (x y : I → Y) : U.restrict (U.piecewise y x) = U.restrict y := by
    funext i
    simp [Finset.restrict]
  have hv (x y : I → Y) : V.restrict (U.piecewise y x) = V.restrict x := by
    funext i
    have hi : (i : I) ∉ U := fun h => Finset.disjoint_left.mp hd h i.property
    simp [Finset.restrict,hi]
  have he (x y : I → Y) : R (U.piecewise y x) = U.piecewise (R y) (R x) := by
    funext i
    by_cases hi : i ∈ U
    · simp [hi,hU hi,R]
    by_cases hs : i ∈ S <;> simp [hi,hs,R]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [W, hu, hv, he]
  have hc := hw (R x) (R y)
  split_ifs <;> simp_all only [zero_mul,mul_zero,le_refl,mul_assoc] <;> tauto

/-- A single-site exchange estimate is sufficient for the leaf bound. -/
theorem blockPoincare_of_exchange (hw : ∀ z, 0 < w z) (hD : 1 ≤ D)
    (hx : ∀ (i : I) x y, w x * w y ≤
      D * w (({i} : Finset I).piecewise y x) * w (({i} : Finset I).piecewise x y))
    (S : Finset I) :
    BlockPoincare w S ((12*D)^S.card) := by
  apply blockPoincare_of_singletons hw hD
  intro T _ i hi
  exact blockCross_of_exchange (Finset.singleton_subset_iff.mpr hi) (by simp) (hx i)

end TFIMCKG
