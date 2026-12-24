module

public import TFIMCKG.NewResults.Erasure.Cost
public import TFIMCKG.NewResults.Assembly.Erasure

/-! The interior commutator in the whole-square case of Appendix L.2.3, p. 157, L5797. -/

public section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder ContinuousFunctionalCalculus

/-- Moving the Gibbs weight through the commutator gives exactly the
shifted defect of (L.3). The partition function cancels. -/
theorem erasure_commutator_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (R P : Matrix n n ℂ) (s : ℝ) :
    let σ := (gibbsDensity Q hQ).matrix
    let F := R * σ^(-s)
    (P*F - F*P)*σ^s = P*R - R*exteriorImaginaryHalf ((2*s) • Q) P := by
  intro σ F
  have hinv : σ^(-s) * σ^s = 1 :=
    CFC.rpow_neg_mul_rpow s (gibbsDensity Q hQ).posDef.isStrictlyPositive
  have hshift : σ^(-s) * P * σ^s = exteriorImaginaryHalf ((2*s) • Q) P := by
    unfold σ
    rw [gibbsDensity_rpow_exp, gibbsDensity_rpow_exp, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Real.exp_add, neg_neg, neg_mul, add_neg_cancel,
      Real.exp_zero, one_smul, shortRoot_shift_eq, gaussianModularAt, Complex.coe_smul,
      Complex.coe_smul]
  unfold F
  rw [sub_mul, mul_assoc P, mul_assoc R, hinv, mul_one, mul_assoc R, mul_assoc R, hshift]

private theorem single_rpow_le {ι : Type*} [Fintype ι] {m : ℕ} (hm : 0 < m)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q)
    (h : ∑ i, d i ^ (2*m) ≤ A * q) (i : ι) :
    d i ≤ A ^ ((2 * (m : ℝ))⁻¹) * q ^ ((2 * (m : ℝ))⁻¹) := by
  have hi := (Finset.single_le_sum (f := fun j => d j ^ (2*m))
    (fun j _ => pow_nonneg (hd j) _) (Finset.mem_univ i)).trans h
  have hp := Real.rpow_le_rpow (pow_nonneg (hd i) _) hi
    (show 0 ≤ ((↑(2*m) : ℝ)⁻¹) by positivity)
  rw [Real.pow_rpow_inv_natCast (hd i) (by positivity), Real.mul_rpow hA hq,
    Nat.cast_mul, Nat.cast_ofNat] at hp
  exact hp

/-- The individual Pauli commutator estimate follows from the total
short-root defect budget, with no further cost in the whole square. -/
theorem erasure_commutator_le {L m : ℕ} (hm : 0 < m) (b : Boundary) (K g : ℝ)
    (Y : SpinCutMatrix (Site L)) {A : ℝ} (hA : 0 < A)
    (hd : shortRootDefect L b K g m Y ≤
      A * gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y)
    (i : Site L × Fin 3) :
    let s := (2 * (m : ℝ))⁻¹
    let σ := (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let R := (Y^2)^s
    let F := R*σ^(-s)
    let P := pauliProposals L i
    schattenEven m ((P*F-F*P)*σ^s) ≤
      A^s * (gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y)^s := by
  intro s σ R F P
  rw [erasure_commutator_eq _ (hamiltonian_isHermitian L b K g) R P s]
  let d (j : Site L × Fin 3) := schattenEven m (pauliProposals L j * R -
    R * exteriorImaginaryHalf ((2*s) • hamiltonian L b K g) (pauliProposals L j))
  exact single_rpow_le hm d (fun _ => schattenEven_nonneg _ _) hA.le
    (gaussianParentForm_nonneg (hamiltonian L b K g) (pauliProposals L) Y) hd i

end TFIMCKG
