module

public import TFIMCKG.GaussianFiniteGap
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Global spin reversal and the centered longitudinal spin insertion of §5. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix BigOperators Matrix.Norms.Operator InnerProductSpace ComplexOrder

/-- Flip every longitudinal bit. -/
def spinReverse (ι : Type*) : SpinConfig ι ≃ SpinConfig ι where
  toFun s i := !s i
  invFun s i := !s i
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

@[simp] theorem spinReverse_apply (ι : Type*) (s : SpinConfig ι) (i : ι) :
    spinReverse ι s i = !(s i) := rfl

@[simp] theorem spinReverse_symm (ι : Type*) :
    (spinReverse ι).symm = spinReverse ι := rfl

theorem spinReverse_flip {ι : Type*} [DecidableEq ι] (i : ι) (s : SpinConfig ι) :
    spinReverse ι (flip i s) = flip i (spinReverse ι s) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [flip_apply_ne h]

@[simp] theorem bondSum_spinReverse {L : ℕ} (b : Boundary) (s : SpinConfig (Site L)) :
    bondSum b (spinReverse _ s) = bondSum b s := by
  unfold bondSum
  apply Finset.sum_congr rfl
  intro e he
  simp only [spinReverse_apply, spin_not]
  rw [Finset.prod_neg, card_bond he]
  norm_num

abbrev spinReversalReindex (L : ℕ) :=
  Matrix.reindexAlgEquiv ℂ ℂ (spinReverse (Site L))

theorem hamiltonian_reversal (L : ℕ) (b : Boundary) (K g : ℝ) :
    spinReversalReindex L (hamiltonian L b K g) = hamiltonian L b K g := by
  have hx (x : Site L) : spinReversalReindex L (pauliX x) = pauliX x := by
    ext t s
    simp only [spinReversalReindex, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, spinReverse_symm, pauliX, ← spinReverse_flip, Equiv.apply_eq_iff_eq]
  have hd : spinReversalReindex L (Matrix.diagonal (fun (s : SpinConfig (Site L)) =>
      ((-K * bondSum b s : ℝ) : ℂ))) =
      Matrix.diagonal (fun s => ((-K * bondSum b s : ℝ) : ℂ)) := by
    ext t s
    simp only [spinReversalReindex, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, spinReverse_symm, Matrix.diagonal_apply,
      Equiv.apply_eq_iff_eq, bondSum_spinReverse]
  unfold hamiltonian
  rw [map_add, map_smul, hd, map_sum]
  simp only [hx]

theorem gibbsState_spinReverse_diag (L : ℕ) (b : Boundary) (K g : ℝ)
    (s : SpinConfig (Site L)) :
    gibbsState (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
      (spinReverse _ s) (spinReverse _ s) =
    gibbsState (hamiltonian L b K g) (hamiltonian_isHermitian L b K g) s s := by
  let Q := hamiltonian L b K g
  let hQ := hamiltonian_isHermitian L b K g
  let e := spinReversalReindex L
  have hq : e Q = Q := hamiltonian_reversal L b K g
  have he : Continuous e := by
    refine continuous_matrix ?_
    intro i j
    exact (continuous_apply ((spinReverse (Site L)).symm j)).comp
      (continuous_apply ((spinReverse (Site L)).symm i))
  have hw : e (gibbsWeight Q) = gibbsWeight Q := by
    unfold gibbsWeight
    calc
      e (NormedSpace.exp (-Q)) = NormedSpace.exp (e (-Q)) :=
        NormedSpace.map_exp e.toAlgHom he (-Q)
      _ = NormedSpace.exp (-Q) := by rw [map_neg, hq]
  have hdiag := congrArg
    (fun m : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ => m s s) hw
  change gibbsWeight Q (spinReverse _ s) (spinReverse _ s) = gibbsWeight Q s s at hdiag
  change gibbsState Q hQ (spinReverse _ s) (spinReverse _ s) = gibbsState Q hQ s s
  unfold gibbsState
  simp only [Matrix.smul_apply, hdiag]

/-- Each longitudinal Pauli spin is centered in the exact finite-volume Gibbs state. -/
theorem gibbsState_trace_pauliZ_zero (L : ℕ) (b : Boundary) (K g : ℝ) (i : Site L) :
    ((gibbsState (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)) *
      pauliZ i).trace = 0 := by
  let ρ := gibbsState (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
  change (ρ * pauliZ i).trace = 0
  have hdiag (s : SpinConfig (Site L)) :
      (ρ * pauliZ i) s s = ρ s s * (spin (s i) : ℂ) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single s]
    · simp [pauliZ]
    · intro t ht hts
      simp [pauliZ, hts]
    · simp
  let f := fun s : SpinConfig (Site L) => ρ s s * (spin (s i) : ℂ)
  have hf (s : SpinConfig (Site L)) : f (spinReverse _ s) = -f s := by
    dsimp [f]
    rw [show ρ (spinReverse _ s) (spinReverse _ s) = ρ s s from
        gibbsState_spinReverse_diag L b K g s]
    simp
  have hsum : (∑ s, f s) = -(∑ s, f s) := by
    calc
      (∑ s, f s) = ∑ s, f (spinReverse _ s) := (Equiv.sum_comp (spinReverse _) f).symm
      _ = -(∑ s, f s) := by simp [hf]
  simp only [Matrix.trace, Matrix.diag, hdiag]
  change (∑ s, f s) = 0
  linear_combination hsum / 2

/-- The literal KMS-centered magnetic insertion, for a site on either boundary geometry. -/
theorem kmsPairing_one_pauliZ_zero (L : ℕ) (b : Boundary) (K g : ℝ) (i : Site L) :
    kmsPairing (hamiltonian L b K g) (hamiltonian_isHermitian L b K g) 1 (pauliZ i) = 0 := by
  rw [kmsPairing_one_left, gibbsState_trace_pauliZ_zero]

/-- The KMS-sandwiched version of the magnetic vector is also Gibbs-orthogonal. -/
theorem tfimGaussianGibbsVector_inner_magnetic_zero
    (L : ℕ) (b : Boundary) (K g : ℝ) (i : Site L) :
    inner ℂ (tfimGaussianGibbsVector L b K g)
      (gaussianVectorizeEquiv _
        (kmsSandwich (hamiltonian L b K g) (hamiltonian_isHermitian L b K g) (pauliZ i))) = 0 := by
  let Q := hamiltonian L b K g
  let hQ := hamiltonian_isHermitian L b K g
  change inner ℂ (gaussianVectorizeEquiv _ (gibbsSqrt Q hQ))
    (gaussianVectorizeEquiv _ (kmsSandwich Q hQ (pauliZ i))) = 0
  rw [gaussianVectorize_inner, ← kmsSandwich_one Q hQ, gaussianHSPairing,
    ← kmsPairing_eq_trace_sandwich]
  exact kmsPairing_one_pauliZ_zero L b K g i

/-- The source's left-inserted vector Zᵢ√σ in §5 is orthogonal to √σ. -/
theorem tfimGaussianGibbsVector_inner_magnetic_left_zero
    (L : ℕ) (b : Boundary) (K g : ℝ) (i : Site L) :
    inner ℂ (tfimGaussianGibbsVector L b K g)
      (gaussianVectorizeEquiv _
        (pauliZ i * gibbsSqrt (hamiltonian L b K g) (hamiltonian_isHermitian L b K g))) = 0 := by
  let Q := hamiltonian L b K g
  let hQ := hamiltonian_isHermitian L b K g
  change inner ℂ (gaussianVectorizeEquiv _ (gibbsSqrt Q hQ))
    (gaussianVectorizeEquiv _ (pauliZ i * gibbsSqrt Q hQ)) = 0
  rw [gaussianVectorize_inner, gaussianHSPairing, (gibbsSqrt_posDef Q hQ).isHermitian.eq,
    ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, gibbsSqrt_mul_self]
  exact gibbsState_trace_pauliZ_zero L b K g i

@[simp] theorem pauliZ_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    pauliZ i * pauliZ i = 1 := by
  have h : pauliZ i = Matrix.diagonal (fun s : SpinConfig ι => (spin (s i) : ℂ)) := by
    ext t s
    by_cases hts : t = s <;> simp [pauliZ, hts]
  rw [h, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr
  funext s
  cases s i <;> simp [spin]

/-- Exact equal-time overlap of the two source §5 vectors. -/
theorem gaussian_magnetic_left_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix (SpinConfig ι) (SpinConfig ι) ℂ) (hQ : Q.IsHermitian) (i j : ι) :
    inner ℂ (gaussianVectorizeEquiv _ (pauliZ i * gibbsSqrt Q hQ))
      (gaussianVectorizeEquiv _ (pauliZ j * gibbsSqrt Q hQ)) =
      (gibbsState Q hQ * (pauliZ i * pauliZ j)).trace := by
  rw [gaussianVectorize_inner, gaussianHSPairing, Matrix.conjTranspose_mul,
    (gibbsSqrt_posDef Q hQ).isHermitian.eq, pauliZ_conjTranspose]
  simp only [← mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [← mul_assoc, gibbsSqrt_mul_self]

/-- The source §5 magnetic probe has unit Hilbert–Schmidt norm. -/
theorem gaussian_magnetic_left_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix (SpinConfig ι) (SpinConfig ι) ℂ) (hQ : Q.IsHermitian) (i : ι) :
    ‖gaussianVectorizeEquiv _ (pauliZ i * gibbsSqrt Q hQ)‖ = 1 := by
  have h := gaussian_magnetic_left_inner Q hQ i i
  rw [pauliZ_mul_self, mul_one, gibbsState_trace, inner_self_eq_norm_sq_to_K] at h
  have hreal := congrArg (@RCLike.re ℂ _) h
  simp only [RCLike.re_ofReal_pow, RCLike.one_re] at hreal
  nlinarith [norm_nonneg (gaussianVectorizeEquiv _ (pauliZ i * gibbsSqrt Q hQ))]

end TFIMCKG
