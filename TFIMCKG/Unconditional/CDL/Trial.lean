module
public import TFIMCKG.Unconditional.CDL.Pair
public import TFIMCKG.ExteriorPhaseTaylor

/-! # Trial eigenbasis and the scalar kernel

Signed eigenvalues of the trial amplitude appear in the gradient.
The square-log derivative is used also at a zero eigenvalue. -/

@[expose] public noncomputable section
namespace TFIMCKG.CDL
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable {Ω Y H C : Matrix n n ℂ} {a c : ℝ}

def trialBasis (hY : Y.IsHermitian) : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ _ (star hY.eigenvectorUnitary)

theorem trialBasis_self (hY : Y.IsHermitian) :
    trialBasis hY Y = Matrix.diagonal (fun i => (hY.eigenvalues i : ℂ)) :=
  hY.conjStarAlgAut_star_eigenvectorUnitary

theorem trialBasis_cfc (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    trialBasis hY (cfc f Y) = Matrix.diagonal (fun i => (f (hY.eigenvalues i) : ℂ)) := by
  rw [hY.cfc_eq, Matrix.IsHermitian.cfc, trialBasis, ← Unitary.conjStarAlgAut_mul_apply]
  simp

theorem trialBasis_trace (hY : Y.IsHermitian) (X : Matrix n n ℂ) :
    (trialBasis hY X).trace = X.trace := by
  rw [trialBasis, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul]

theorem trialBasis_norm (hY : Y.IsHermitian) (X : Matrix n n ℂ) :
    Real.sqrt (∑ r : n × n, ‖trialBasis hY X r.1 r.2‖^2) = ‖gaussianVectorizeEquiv n X‖ := by
  rw [Fintype.sum_prod_type]
  change Real.sqrt (gaussianHSNormSq (trialBasis hY X)) = _
  have hh : cutHSNorm (trialBasis hY X) = cutHSNorm X :=
    cutHSNorm_unitary_conjugation (star hY.eigenvectorUnitary) X
  rw [← cutHSNorm_sq, hh, cutHSNorm_sq, ← gaussianVectorize_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem pair_trace (hY : Y.IsHermitian) (H C : Matrix n n ℂ)
    {X W : Matrix n n ℂ} {x w : n → ℂ}
    (hx : trialBasis hY X = Matrix.diagonal x)
    (hw : trialBasis hY W = Matrix.diagonal w) :
    (H*X*C*W).trace = ∑ r : n × n,
      trialBasis hY H r.1 r.2 * x r.2 * trialBasis hY C r.2 r.1 * w r.1 := by
  rw [← trialBasis_trace hY, map_mul, map_mul, map_mul, hx, hw, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  simp only [Matrix.mul_diagonal]

theorem pairTerm_kernel (hY : Y.IsHermitian) (h : RootMode Ω H a) (g : RootMode Ω C c)
    (hΩ : (Ω*Ω).PosDef) :
    pairTerm Y Ω H C = ∑ r : n × n,
      logKernel (Real.log (hY.eigenvalues r.1) - Real.log (hY.eigenvalues r.2))
        (hY.eigenvalues r.1) (hY.eigenvalues r.2) a c *
        trialBasis hY H r.1 r.2 * trialBasis hY C r.2 r.1 := by
  have h₁ : trialBasis hY 1 = Matrix.diagonal (fun _ => 1) := by
    rw [map_one, Matrix.diagonal_one]
  have h₂ : trialBasis hY (Y*Y) = Matrix.diagonal (fun i => (hY.eigenvalues i : ℂ)^2) := by
    rw [map_mul, trialBasis_self, Matrix.diagonal_mul_diagonal]
    simp only [sq]
  have hT := trialBasis_self hY
  have hD := trialBasis_cfc hY entropyTraceSquareLogD
  rw [pairTerm_modes h g hΩ, pair_trace hY H C hT hD, pair_trace hY H C hD hT,
    pair_trace hY H C hT hT, pair_trace hY H C h₁ h₂, pair_trace hY H C h₂ h₁]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold entropyTraceSquareLogD logKernel
  push_cast
  ring


variable {Q : Matrix n n ℂ}

/-- Coordinates in the trial basis of a single Gibbs mode, with the
trial pair first and the energy pair second. -/
def coeff (hY : Y.IsHermitian) (hQ : Q.IsHermitian) (X : Matrix n n ℂ)
    (r p : n × n) : ℂ := trialBasis hY (bohrEntry hQ X p.1 p.2) r.1 r.2

theorem pairTerm_full [Nonempty n] (hY : Y.IsHermitian) (hQ : Q.IsHermitian)
    (H C : Matrix n n ℂ) :
    pairTerm Y (gibbsSqrt Q hQ) H C =
      ∑ r : n × n, ∑ p : n × n, ∑ q : n × n,
        logKernel (Real.log (hY.eigenvalues r.1) - Real.log (hY.eigenvalues r.2))
          (hY.eigenvalues r.1) (hY.eigenvalues r.2) (frequency hQ p) (frequency hQ q) *
          coeff hY hQ H r p * coeff hY hQ C r.swap q := by
  have hΩ : (gibbsSqrt Q hQ * gibbsSqrt Q hQ).PosDef := by
    rw [gibbsSqrt_mul_self]; exact gibbsState_posDef Q hQ
  conv_lhs => rw [← sum_entries hQ H, ← sum_entries hQ C, pairTerm_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact pairTerm_kernel hY (entry_isMode hQ H p).root (entry_isMode hQ C q).root hΩ

end TFIMCKG.CDL
