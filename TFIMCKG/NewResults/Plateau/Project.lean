module

public import TFIMCKG.NewResults.Packing.Flip
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Spectrum of the odd part of a transfer

Appendix I.5.4 and I.7.1, L4725 and L4784. The involution commutes
with the transfer, so one orthogonal projection suffices for every
positive power. The Perron contribution cancels on the odd subspace.
-/

public noncomputable section
namespace TFIMCKG.TransferSpectrum

open Matrix Filter
open scoped Topology

variable {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}
    (S : TransferSpectrum T) {P : Equiv.Perm X}

/-- Projection onto functions that change sign under the permutation. -/
private def oddProjector (P : Equiv.Perm X) : Matrix X X ℝ :=
  (2 : ℝ)⁻¹ • (1 - P.permMatrix ℝ)

include S in
private theorem transfer_psd : T.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, S.transpose_eq]
  · have h := S.root_mul_sq_le v 1
    rw [pow_one, pow_one] at h
    rw [star_trivial]
    exact (mul_nonneg S.root_pos.le (sq_nonneg _)).trans h

variable (hP : Function.Involutive P)
    (hT : ∀ (n : ℕ) (x y : X), (T ^ n) (P x) (P y) = (T ^ n) x y)

include hP

omit [Fintype X] [DecidableEq X] in
private theorem inv_perm_eq : P⁻¹ = P := by
  ext x
  apply P.injective
  exact (P.apply_symm_apply x).trans (hP x).symm

omit [Fintype X] in
private theorem oddProjector_hermitian : (oddProjector P).IsHermitian := by
  rw [IsHermitian, oddProjector, conjTranspose_smul, star_trivial, conjTranspose_sub,
    conjTranspose_one, conjTranspose_permMatrix, inv_perm_eq hP]

private theorem oddProjector_idempotent : IsIdempotentElem (oddProjector P) := by
  have hs : P * P = 1 := Equiv.ext hP
  rw [IsIdempotentElem, oddProjector, smul_mul_assoc, mul_smul_comm, sub_mul, one_mul,
    mul_sub, mul_one, ← permMatrix_mul, hs, permMatrix_one]
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  ring

private theorem mul_oddProjector_apply (A : Matrix X X ℝ) (x y : X) :
    (A * oddProjector P) x y = (A x y - A x (P y)) / 2 := by
  have hp : P.symm = P := inv_perm_eq hP
  rw [oddProjector, mul_smul_comm, mul_sub, mul_one, Equiv.Perm.permMatrix,
    PEquiv.mul_toMatrix_toPEquiv, hp, Matrix.smul_apply, Matrix.sub_apply, submatrix_apply, id_eq,
    smul_eq_mul, div_eq_inv_mul]

include hT

private theorem oddProjector_commute : Commute T (oddProjector P) := by
  show T * oddProjector P = oddProjector P * T
  ext x y
  have he : T (P x) y = T x (P y) := by
    simpa only [pow_one, hP y] using hT 1 x (P y)
  rw [mul_oddProjector_apply hP, oddProjector, smul_mul_assoc, sub_mul, one_mul,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.smul_apply, Matrix.sub_apply,
    submatrix_apply, id_eq, he, smul_eq_mul, div_eq_inv_mul]

/-- Commutation and idempotence identify the one-sided projection with
compression on both sides. This gives positive semidefiniteness. -/
private theorem odd_psd : (S.root⁻¹ • (T * oddProjector P)).PosSemidef := by
  have h := S.transfer_psd.conjTranspose_mul_mul_same (oddProjector P)
  rw [(oddProjector_hermitian hP).eq, ← (oddProjector_commute hP hT).eq,
    Matrix.mul_assoc, (oddProjector_idempotent hP).eq] at h
  exact h.smul (inv_nonneg.mpr S.root_pos.le)

private theorem odd_trace {n : ℕ} (hn : 1 ≤ n) :
    ((S.root⁻¹ • (T * oddProjector P)) ^ n).trace = S.oddMass P n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [smul_pow, (oddProjector_commute hP hT).mul_pow,
    (oddProjector_idempotent hP).pow_succ_eq, trace_smul, smul_eq_mul, oddMass]
  simp only [Matrix.trace, diag_apply, mul_oddProjector_apply hP, ← Finset.sum_div,
    Finset.sum_sub_distrib, inv_pow]
  rw [div_eq_mul_inv _ (2 * _), mul_inv]
  ring

omit hP in
private theorem oddMass_tendsto :
    Tendsto (S.oddMass P) atTop (𝓝 0) := by
  have hz (x : X) : Tendsto
      (fun n : ℕ => (T ^ n) x x / S.root ^ n - (T ^ n) x (P x) / S.root ^ n)
      atTop (𝓝 0) := by
    have hv : S.vec (P x) = S.vec x := S.vec_eq_of_diag (fun n => hT n x x)
    simpa only [hv, sub_self] using (S.tendsto_power_div x x).sub (S.tendsto_power_div x (P x))
  have hl := (tendsto_finsetSum Finset.univ fun x _ => hz x).div_const (2 : ℝ)
  change Tendsto (fun n => S.oddMass P n) atTop (𝓝 0)
  simpa only [oddMass, Matrix.trace, diag_apply, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← sub_div, div_mul_eq_div_div_swap, Finset.sum_const_zero, zero_div] using hl

/-- A fixed list of eigenvalue ratios realizes every positive odd moment.
It is padded with zeros on the even subspace. -/
theorem exists_odd_spectrum :
    ∃ u : X → ℝ, (∀ i, u i ∈ Set.Ico (0 : ℝ) 1) ∧
      ∀ n : ℕ, 1 ≤ n → S.oddMass P n = ∑ i, u i ^ n := by
  let B := S.root⁻¹ • (T * oddProjector P)
  have hb : B.PosSemidef := S.odd_psd hP hT
  let H := hb.isHermitian
  let u := H.eigenvalues
  have hm (n : ℕ) (hn : 1 ≤ n) : S.oddMass P n = ∑ i, u i ^ n := by
    rw [← S.odd_trace hP hT hn]
    change (B ^ n).trace = _
    conv_lhs =>
      rw [H.spectral_theorem, ← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply]
    rw [trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, trace_diagonal]
    rfl
  refine ⟨u, fun i => ⟨hb.eigenvalues_nonneg i, ?_⟩, hm⟩
  obtain ⟨n, hn, hu⟩ := ((eventually_ge_atTop 1).and
    ((S.oddMass_tendsto hT).eventually (gt_mem_nhds zero_lt_one))).exists
  have hi : u i ^ n ≤ S.oddMass P n := by
    rw [hm n hn]
    exact Finset.single_le_sum (f := fun j => u j ^ n)
      (fun j _ => pow_nonneg (hb.eigenvalues_nonneg j) _) (Finset.mem_univ i)
  exact lt_of_not_ge fun h => hu.not_ge ((one_le_pow₀ h).trans hi)

end TFIMCKG.TransferSpectrum
