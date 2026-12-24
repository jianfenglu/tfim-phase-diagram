module

public import TFIMCKG.NewResults.Erasure.Slice
public import TFIMCKG.NewResults.ShortRoot.Defect

/-! The prefix average with the true weight on C × P, p. 157, L5799.
An extra register O remains passive throughout. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
  ContinuousFunctionalCalculus

variable {m : ℕ} {c p o : Type*} [Fintype c] [Fintype p] [Fintype o]
  [DecidableEq c] [DecidableEq p] [DecidableEq o]

/-- Normalization, inversion and powers of the short root. -/
theorem schattenEven_faithful_root {n : Type*} [Fintype n] [DecidableEq n]
    (hm : 0 < m) (σ : FaithfulDensityMatrix n) :
    let s := (2 * (m : ℝ))⁻¹
    let T := σ.matrix ^ s
    T.IsHermitian ∧ T^(2*m) = σ.matrix ∧ schattenEven m T = 1 ∧
      T * σ.matrix ^ (-s) = 1 := by
  intro s T
  have ht : T.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian
  have hp : T ^ (2*m) = σ.matrix := by
    rw [← CFC.rpow_natCast _ (2*m) CFC.rpow_nonneg, Nat.cast_mul, Nat.cast_ofNat]
    exact CFC.rpow_inv_rpow σ.matrix (2 * (m : ℝ)) (by positivity) σ.posDef.isStrictlyPositive
  refine ⟨ht, hp, ?_, CFC.rpow_mul_rpow_neg s σ.posDef.isStrictlyPositive⟩
  rw [schattenEven, ht.eq, ← sq, ← pow_mul, hp, σ.trace_one, Complex.one_re, Real.one_rpow]

/-- Relabel C × P as P × C and extend by the identity on O. -/
def prefixWeight (o : Type*) [Fintype o] [DecidableEq o] :
    Matrix (c × p) (c × p) ℂ →⋆ₐ[ℂ] Matrix (p × c × o) (p × c × o) ℂ :=
  (exteriorRegisterReindex (Equiv.prodAssoc p c o)).toStarAlgHom.comp
    (physicalIdleEmbedding.comp (exteriorRegisterReindex (Equiv.prodComm c p)).toStarAlgHom)

theorem prefixWeight_product (B : Matrix c c ℂ) (A : Matrix p p ℂ) :
    prefixWeight o (B ⊗ₖ A) = A ⊗ₖ (B ⊗ₖ (1 : Matrix o o ℂ)) := by
  ext ⟨i,x,a⟩ ⟨j,y,b⟩
  change (B x y * A i j) * (1 : Matrix o o ℂ) a b = A i j * (B x y * (1 : Matrix o o ℂ) a b)
  ring

theorem schattenEven_prefix_product (hm : 0 < m)
    (θ : FaithfulDensityMatrix (c × p)) (νC : FaithfulDensityMatrix c)
    (νP : FaithfulDensityMatrix p) (X : Matrix (p × c × o) (p × c × o) ℂ) :
    let s := (2 * (m : ℝ))⁻¹
    let N := (νC.matrix ^ s) ⊗ₖ (νP.matrix ^ s)
    let V := (νC.matrix ^ (-s)) ⊗ₖ (νP.matrix ^ (-s))
    schattenEven m (prefixProjection θ.matrix X * prefixWeight o N) ≤
      schattenEven m (X * prefixWeight o N) * ‖V * θ.matrix ^ s‖ := by
  intro s N V
  obtain ⟨hR, hθ, h1, _⟩ := schattenEven_faithful_root hm θ
  obtain ⟨_, _, hB, hV⟩ := schattenEven_faithful_root hm νC
  obtain ⟨_, _, hA, hW⟩ := schattenEven_faithful_root hm νP
  have h := schattenEven_prefixProjection_product hm _ hR h1 _ _ hB hV _ _ hA hW
    ((νC.matrix ^ s) ⊗ₖ (1 : Matrix o o ℂ)) X
  rw [hθ] at h
  unfold N
  rw [prefixWeight_product]
  exact h

private theorem prefix_change_weight (hm : 0 < m)
    (X : Matrix (p × c × o) (p × c × o) ℂ)
    (A B V : Matrix (c × p) (c × p) ℂ) (h : A*V = 1) :
    schattenEven m (X * prefixWeight o B) ≤
      schattenEven m (X * prefixWeight o A) * ‖V*B‖ := by
  have hv : ‖prefixWeight o (V*B)‖ ≤ ‖V*B‖ :=
    NonUnitalStarAlgHom.norm_apply_le (prefixWeight o) _
  have ht := (schattenEven_mul_right_le hm (X * prefixWeight o A)
    (prefixWeight o (V*B))).trans (mul_le_mul_of_nonneg_left hv (schattenEven_nonneg _ _))
  rwa [mul_assoc, ← map_mul, ← mul_assoc, h, one_mul] at ht

/-- In the original weighted norm, the cost is one forward and two
reverse weight changes. The spectator dimension is absent. -/
theorem schattenEven_prefix_bound (hm : 0 < m)
    (θ : FaithfulDensityMatrix (c × p)) (νC : FaithfulDensityMatrix c)
    (νP : FaithfulDensityMatrix p) (X : Matrix (p × c × o) (p × c × o) ℂ) :
    let s := (2 * (m : ℝ))⁻¹
    let N := (νC.matrix ^ s) ⊗ₖ (νP.matrix ^ s)
    let V := (νC.matrix ^ (-s)) ⊗ₖ (νP.matrix ^ (-s))
    let T := prefixWeight o (θ.matrix ^ s)
    schattenEven m (prefixProjection θ.matrix X * T) ≤
      schattenEven m (X * T) * ‖θ.matrix ^ (-s) * N‖ * ‖V * θ.matrix ^ s‖^2 := by
  intro s N V T
  have hθ := CFC.rpow_mul_rpow_neg s θ.posDef.isStrictlyPositive
  have hN : N * V = 1 := by
    unfold N V
    rw [← Matrix.mul_kronecker_mul,
      CFC.rpow_mul_rpow_neg s νC.posDef.isStrictlyPositive,
      CFC.rpow_mul_rpow_neg s νP.posDef.isStrictlyPositive, Matrix.one_kronecker_one]
  refine (prefix_change_weight hm _ N _ V hN).trans ?_
  rw [sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((schattenEven_prefix_product hm θ νC νP X).trans ?_)
    (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (prefix_change_weight hm X _ N _ hθ) (norm_nonneg _)

end TFIMCKG
