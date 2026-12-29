module
public import TFIMCKG.Unconditional.CDL.Trial

/-! # Filtered endpoints of the scalar contraction

The Gibbs mode coordinates carry the logarithmic clock, including the
quadratic multiplier. Interchanging trial indices on the second factor
does not affect its Hilbert–Schmidt norm. -/

@[expose] public noncomputable section
namespace TFIMCKG.CDL
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {Q Y X : Matrix n n ℂ} {a : ℝ}

theorem IsMode.trial_entry {hQ : Q.IsHermitian} (h : IsMode hQ X a)
    (hY : Y.IsHermitian) (r : n × n) :
    trialBasis hY (entropyWeightedComm (entropyGibbsFourthUnit Q hQ) X Y) r.1 r.2 =
      gradient a (hY.eigenvalues r.1) (hY.eigenvalues r.2) * trialBasis hY X r.1 r.2 := by
  rw [h.weightedComm, map_sub, map_smul, map_smul, map_mul, map_mul, trialBasis_self]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
    Matrix.mul_diagonal, gradient]
  ring

private theorem filtered_sum (hQ : Q.IsHermitian) (X Y : Matrix n n ℂ) (t : ℝ) :
    entropyWeightedComm (entropyGibbsFourthUnit Q hQ) (entropyModularFilter hQ X t) Y =
      ∑ p : n × n, clockFactor (frequency hQ p) t •
        entropyWeightedComm (entropyGibbsFourthUnit Q hQ) (bohrEntry hQ X p.1 p.2) Y := by
  rw [modularFilter_sum]
  simp only [entropyWeightedComm, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, Finset.sum_sub_distrib]

theorem filtered_entry (hY : Y.IsHermitian) (hQ : Q.IsHermitian) (X : Matrix n n ℂ)
    (t : ℝ) (r : n × n) :
    trialBasis hY (entropyWeightedComm (entropyGibbsFourthUnit Q hQ)
      (entropyModularFilter hQ X t) Y) r.1 r.2 =
      clockSum (frequency hQ) (fun p =>
        gradient (frequency hQ p) (hY.eigenvalues r.1) (hY.eigenvalues r.2) *
          coeff hY hQ X r p) t := by
  simp only [filtered_sum, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, clockSum, coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [(entry_isMode hQ X p).trial_entry hY r]

theorem signal_eq (hY : Y.IsHermitian) (hQ : Q.IsHermitian) (X : Matrix n n ℂ)
    (e : n × n ≃ n × n) :
    signalIntegral (frequency hQ)
      (gradientCoeffs (frequency hQ) (fun r => hY.eigenvalues (e r).1)
        (fun r => hY.eigenvalues (e r).2) (fun r => coeff hY hQ X (e r))) =
      entropyEndpointIntegral hQ X Y := by
  unfold signalIntegral entropyEndpointIntegral
  congr 1
  funext t
  congr 1
  unfold entropyFilteredEndpointNorm signalNorm
  rw [← trialBasis_norm hY]
  congr 1
  refine Eq.trans ?_ (e.sum_comp _)
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [filtered_entry]
  rfl

end TFIMCKG.CDL
