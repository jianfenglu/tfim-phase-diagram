module

public import TFIMCKG.OrderedFiniteGHSInterpolation

/-!
# The third truncated correlation as a four-replica moment

The calculation is valid for any finite law and any three observables.
The two successive doublings keep the expansion to eight terms at a time.
-/

@[expose] public noncomputable section
namespace TFIMCKG.GHS

variable {Ω : Type}

/-- The law of two independent replicas. -/
def pairLaw (q : Ω → ℝ) (p : Ω × Ω) : ℝ := q p.1 * q p.2

variable [Fintype Ω]

private theorem pairLaw_sum {q : Ω → ℝ} (hq : ∑ s, q s = 1) :
    ∑ p, pairLaw q p = 1 := by
  simp only [Fintype.sum_prod_type, pairLaw, ← Finset.mul_sum, hq, mul_one]

private def paired (q : Ω → ℝ) (F : Ω → Ω → ℝ) : ℝ :=
  disorderedLawMean (pairLaw q) (Function.uncurry F)

private theorem paired_add (q : Ω → ℝ) (F G : Ω → Ω → ℝ) :
    paired q (fun s t => F s t + G s t) = paired q F + paired q G := by
  simp only [paired, disorderedLawMean, Function.uncurry, mul_add, Finset.sum_add_distrib]

private theorem paired_sub (q : Ω → ℝ) (F G : Ω → Ω → ℝ) :
    paired q (fun s t => F s t - G s t) = paired q F - paired q G := by
  simp only [paired, disorderedLawMean, Function.uncurry, mul_sub, Finset.sum_sub_distrib]

private theorem paired_mul (q F G : Ω → ℝ) :
    paired q (fun s t => F s * G t) = disorderedLawMean q F * disorderedLawMean q G := by
  unfold paired disorderedLawMean
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
    simp only [pairLaw, Function.uncurry]
    ring

variable {q : Ω → ℝ} (hq : ∑ s, q s = 1)
include hq

private theorem paired_left (F : Ω → ℝ) :
    paired q (fun s _ => F s) = disorderedLawMean q F := by
  simpa only [disorderedLawMean, mul_one, hq] using paired_mul q F (fun _ => 1)

private theorem paired_right (F : Ω → ℝ) :
    paired q (fun _ t => F t) = disorderedLawMean q F := by
  simpa only [disorderedLawMean, one_mul, mul_one, hq] using paired_mul q (fun _ => 1) F

private theorem mean_difference (F : Ω → ℝ) :
    disorderedLawMean (pairLaw q) (fun p => F p.1 - F p.2) = 0 := by
  change paired q (fun s t => F s - F t) = 0
  rw [paired_sub, paired_left hq, paired_right hq, sub_self]

private theorem outer_pair (X Y Z : Ω → ℝ)
    (hY : disorderedLawMean q Y = 0) (hZ : disorderedLawMean q Z = 0) :
    paired q (fun s t => (X s - X t) * (Y s + Y t) * (Z t - Z s)) =
      -2 * (disorderedLawMean q (fun s => X s * Y s * Z s) -
        disorderedLawMean q X * disorderedLawMean q (fun s => Y s * Z s)) := by
  have h (s t : Ω) : (X s - X t) * (Y s + Y t) * (Z t - Z s) =
      X s * Y s * Z t - X s * Y s * Z s + X s * (Y t * Z t) - X s * Z s * Y t -
      Y s * (X t * Z t) + Y s * Z s * X t - X t * Y t * Z t + Z s * (X t * Y t) := by ring
  simp only [h, paired_add, paired_sub, paired_mul, paired_left hq, paired_right hq, hY, hZ]
  ring

private theorem inner_pair (F G H : Ω → ℝ) :
    disorderedLawMean (pairLaw q) (fun p =>
      (F p.1 + F p.2) * (G p.1 - G p.2) * (H p.1 - H p.2)) -
    disorderedLawMean (pairLaw q) (fun p => F p.1 + F p.2) *
      disorderedLawMean (pairLaw q) (fun p => (G p.1 - G p.2) * (H p.1 - H p.2)) =
      2 * orderedLawThird q F G H := by
  change paired q (fun s t => (F s + F t) * (G s - G t) * (H s - H t)) -
    paired q (fun s t => F s + F t) * paired q (fun s t => (G s - G t) * (H s - H t)) = _
  have h (s t : Ω) : (F s + F t) * (G s - G t) * (H s - H t) =
      F s * G s * H s - F s * G s * H t - F s * H s * G t + F s * (G t * H t) +
      G s * H s * F t - G s * (F t * H t) - H s * (F t * G t) + F t * G t * H t := by ring
  have k (s t : Ω) : (G s - G t) * (H s - H t) =
      G s * H s - G s * H t - H s * G t + G t * H t := by ring
  simp only [h, k, paired_add, paired_sub, paired_mul, paired_left hq, paired_right hq,
    orderedLawThird]
  ring

/-- The product of rows B, C and D has mean minus four times the third cumulant. -/
theorem third_replica_identity (F G H : Ω → ℝ) :
    disorderedLawMean (pairLaw (pairLaw q)) (fun p =>
      ((F p.1.1 + F p.1.2) - (F p.2.1 + F p.2.2)) *
      ((G p.1.1 - G p.1.2) + (G p.2.1 - G p.2.2)) *
      ((H p.2.1 - H p.2.2) - (H p.1.1 - H p.1.2))) = -4 * orderedLawThird q F G H := by
  refine (outer_pair (pairLaw_sum hq) (fun p => F p.1 + F p.2)
    (fun p => G p.1 - G p.2) (fun p => H p.1 - H p.2)
    (mean_difference hq G) (mean_difference hq H)).trans ?_
  rw [inner_pair hq F G H]
  ring

end TFIMCKG.GHS
