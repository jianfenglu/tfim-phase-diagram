module

public import TFIMCKG.FaithfulAbsorptionReduction
public import TFIMCKG.RegionalStateDistance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! At time zero a faithful Gibbs state has trace distance uniformly below
one from every input state, including singular inputs. This gives a common
one-site threshold for the two boundary conditions in the rapid mixing bound. -/

@[expose] public noncomputable section

namespace TFIMCKG.Mixing

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem state_le_one [Nonempty n] {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) : ρ ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg ρ hρ.nonneg).mp
  have hs := CStarAlgebra.norm_mem_spectrum_of_nonneg ρ hρ.nonneg
  rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at hs
  obtain ⟨i, hi⟩ := hs
  have hsum : (∑ j, hρ.isHermitian.eigenvalues j) = 1 := by
    simpa [ht, Complex.re_sum] using congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues.symm
  rw [← hi, ← hsum]
  exact Finset.single_le_sum (fun j _ => hρ.eigenvalues_nonneg j) (Finset.mem_univ i)

private theorem traceNorm_of_positive_trace {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 < c) (ht : A.trace = c) : matrixTraceNorm A = c := by
  have hn : (c⁻¹ • A).trace = 1 := by
    rw [Matrix.trace_smul, ht, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne')]
  have h := matrixTraceNorm_posSemidef_one (hA.smul (inv_pos.mpr hc).le) hn
  rw [matrixTraceNorm_real_smul, abs_of_pos (inv_pos.mpr hc), inv_mul_eq_one₀ hc.ne'] at h
  exact h.symm

private theorem distance_bound [Nonempty n] {σ : Matrix n n ℂ} (hσ : σ.PosDef)
    (htσ : σ.trace = 1) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 →
      matrixTraceNorm (ρ - σ) / 2 ≤ u := by
  obtain ⟨r, hr, hfloor⟩ :=
    (CFC.exists_pos_algebraMap_le_iff σ hσ.isHermitian.isSelfAdjoint).2
      (fun _ hx => hσ.isStrictlyPositive.spectrum_pos hx)
  rw [Algebra.algebraMap_eq_smul_one] at hfloor
  let δ := min r (1 / 2)
  have hd : 0 < δ := lt_min hr (by norm_num)
  have hu : 0 < 1 - δ := sub_pos.mpr ((min_le_right r _).trans_lt (by norm_num))
  refine ⟨1 - δ, hu, sub_lt_self 1 hd, ?_⟩
  intro ρ hρ ht
  have hle : δ • ρ ≤ σ :=
    (smul_le_smul_of_nonneg_left (state_le_one hρ ht) hd.le).trans
      ((smul_le_smul_of_nonneg_right (min_le_left r _) zero_le_one).trans hfloor)
  have h1 : matrixTraceNorm (ρ - δ • ρ) = 1 - δ := by
    rw [show ρ - δ • ρ = (1 - δ) • ρ by rw [sub_smul, one_smul],
      matrixTraceNorm_real_smul, abs_of_pos hu, matrixTraceNorm_posSemidef_one hρ ht, mul_one]
  have h2 : matrixTraceNorm (σ - δ • ρ) = 1 - δ := by
    apply traceNorm_of_positive_trace (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)) hu
    rw [Matrix.trace_sub, htσ, Matrix.trace_smul, ht, Complex.real_smul, mul_one,
      Complex.ofReal_sub, Complex.ofReal_one]
  have h := matrixTraceNorm_triangle ρ (δ • ρ) σ
  rw [matrixTraceNorm_sub_comm (δ • ρ) σ, h1, h2] at h
  linarith

private theorem evolution_zero {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    gaussianStateEvolution hQ p 0 ρ = ρ := by
  let T := (gaussianUnweightedVectorGenerator hQ p).toContinuousLinearMap
  have h : NormedSpace.exp ((0 : ℂ) • T) = 1 := by
    rw [zero_smul ℂ T, NormedSpace.exp_zero]
  change (gaussianVectorizeEquiv n).symm (NormedSpace.exp (((0 : ℝ) : ℂ) • T)
    (gaussianVectorizeEquiv n ρ)) = ρ
  rw [Complex.ofReal_zero, h]
  exact (gaussianVectorizeEquiv n).symm_apply_apply ρ

/-- Uniform one-site bound for the physical half trace distance at time zero. -/
theorem initial_bound (K g : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ ∀ (b : Boundary)
      (ρ : Matrix (SpinConfig (Site 1)) (SpinConfig (Site 1)) ℂ),
      ρ.PosSemidef → ρ.trace = 1 →
      matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian 1 b K g)
        (pauliProposals 1) 0 ρ - gibbsState _ (hamiltonian_isHermitian 1 b K g)) / 2 ≤ u := by
  have hb (b : Boundary) := distance_bound
    (gibbsState_posDef _ (hamiltonian_isHermitian 1 b K g)) (gibbsState_trace _ _)
  obtain ⟨u, hu, hu', hfree⟩ := hb .free
  obtain ⟨v, _, hv', hperiodic⟩ := hb .periodic
  refine ⟨max u v, hu.trans_le (le_max_left _ _), max_lt hu' hv', ?_⟩
  intro b ρ hρ ht
  rw [evolution_zero]
  cases b with
  | free => exact (hfree ρ hρ ht).trans (le_max_left _ _)
  | periodic => exact (hperiodic ρ hρ ht).trans (le_max_right _ _)

end TFIMCKG.Mixing
