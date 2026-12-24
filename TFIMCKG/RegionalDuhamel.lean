module

public import TFIMCKG.RegionalHaarLocalization
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Contractive physical regional evolution and its linear-in-time cut error.
All superoperator norms in this file are induced by the matrix L2 operator norm. -/

@[expose] public noncomputable section

namespace TFIMCKG

open Set NormedSpace
open scoped Matrix Matrix.Norms.L2Operator Kronecker BigOperators CStarAlgebra ComplexOrder MatrixOrder

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

private def dAmplify : Matrix n n ℂ →⋆ₐ[ℂ] Matrix (ι×n) (ι×n) ℂ where
  toFun A := (1 : Matrix ι ι ℂ) ⊗ₖ A
  map_add' _ _ := Matrix.kronecker_add _ _ _
  map_zero' := by ext i j; simp [Matrix.kroneckerMap]
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, one_mul]
  commutes' r := by
    change (1 : Matrix ι ι ℂ) ⊗ₖ (algebraMap ℂ (Matrix n n ℂ) r) = _
    rw [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul, Matrix.one_kronecker_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' A := by simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]

omit [DecidableEq n] [DecidableEq ι] in
private theorem dColGram (Γ : ι → Matrix n n ℂ) :
    (regionalKrausColumn Γ)ᴴ * regionalKrausColumn Γ = ∑ a, (Γ a)ᴴ * Γ a := by
  ext i j
  simp [regionalKrausColumn, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply]

omit [DecidableEq n] in
private theorem dKrausStinespring (Γ : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    entropyKrausChannel Γ A = (regionalKrausColumn Γ)ᴴ *
      ((1 : Matrix ι ι ℂ) ⊗ₖ A) * regionalKrausColumn Γ := by
  ext i j
  simp [entropyKrausChannel, Matrix.sum_apply, Matrix.mul_apply, regionalKrausColumn,
    Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.kroneckerMap, Fintype.sum_prod_type,
    mul_ite, ite_mul, Finset.sum_ite_irrel, Finset.sum_mul]

/-- Unitality of a finite Kraus list gives norm contractivity on all inputs,
not just on the selfadjoint part, by the finite Stinespring isometry. -/
theorem regionalKraus_norm_le [Nonempty n] (Γ : ι → Matrix n n ℂ)
    (hu : (∑ a, (Γ a)ᴴ * Γ a) = 1) (A : Matrix n n ℂ) :
    ‖entropyKrausChannel Γ A‖ ≤ ‖A‖ := by
  let W := regionalKrausColumn Γ
  have hW : ‖W‖ * ‖W‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, dColGram, hu, norm_one]
  have hw : ‖W‖ = 1 := by nlinarith [norm_nonneg W]
  have hA : ‖(1 : Matrix ι ι ℂ) ⊗ₖ A‖ ≤ ‖A‖ :=
    NonUnitalStarAlgHom.norm_apply_le (dAmplify (ι := ι) (n := n)) A
  rw [dKrausStinespring]
  calc
    _ ≤ ‖Wᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ A)‖ * ‖W‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Wᴴ‖ * ‖(1 : Matrix ι ι ℂ) ⊗ₖ A‖) * ‖W‖ := by
      gcongr; apply Matrix.l2_opNorm_mul
    _ ≤ ‖A‖ := by rw [Matrix.l2_opNorm_conjTranspose, hw, one_mul, mul_one]; exact hA

omit [DecidableEq ι] in
/-- Operator-norm contraction of the literal physical Heisenberg map. -/
theorem gaussianRegionalSemigroup_norm_le [Nonempty n]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap)‖ ≤ 1 := by
  let Φ := gaussianRegionalSemigroupCP hQ p hp t ht
  have hr := entropyCanonicalKraus_of_unital_cp Φ (gaussianRegionalSemigroupCP_unital hQ p hp t ht)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖Φ A‖ ≤ 1 * ‖A‖
  rw [hr.1, one_mul]
  exact regionalKraus_norm_le _ hr.2 A

section Banach

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

/-- A Duhamel cutoff bound with no exponential-in-time Grönwall loss. It
requires contractivity only over the interval of comparison. -/
theorem regional_contractive_exp_sub_le (A B : E) (t : ℝ) (ht : 0 ≤ t)
    (hA : ∀ s ∈ Icc 0 t, ‖exp (s • A)‖ ≤ 1)
    (hB : ∀ s ∈ Icc 0 t, ‖exp (s • B)‖ ≤ 1) :
    ‖exp (t • A) - exp (t • B)‖ ≤ t * ‖A-B‖ := by
  let f (s : ℝ) := exp (s • A) * exp ((t-s) • B)
  let D (s : ℝ) := exp (s • A) * (A-B) * exp ((t-s) • B)
  have hd (s : ℝ) : HasDerivAt f (D s) s := by
    have h₁ := hasDerivAt_exp_smul_const A s
    have h₂ := (hasDerivAt_exp_smul_const' B (t-s)).scomp s
      ((hasDerivAt_id s).const_sub t)
    convert h₁.mul h₂ using 1
    · rfl
    · simp [D, sub_mul, mul_sub, mul_assoc]; abel
  have hb (s : ℝ) (hs : s ∈ Ico 0 t) : ‖D s‖ ≤ ‖A-B‖ := by
    calc
      _ ≤ ‖exp (s • A)‖ * ‖A-B‖ * ‖exp ((t-s) • B)‖ := by
        apply (norm_mul_le _ _).trans
        gcongr; exact norm_mul_le _ _
      _ ≤ 1 * ‖A-B‖ * 1 := by
        gcongr
        · exact hA s ⟨hs.1,hs.2.le⟩
        · exact hB (t-s) ⟨sub_nonneg.mpr hs.2.le,sub_le_self _ hs.1⟩
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s ∈ Icc 0 t) => (hd s).hasDerivWithinAt) hb t ⟨ht,le_rfl⟩
  simpa [f, mul_comm t ‖A-B‖] using h

end Banach


omit [DecidableEq ι] in
/-- Exact physical Duhamel comparison for any pair of finite regional
Gaussian generators on a common ambient spin algebra. This in particular
compares full Hamiltonian and cut Hamiltonian, with the same region of proposals. -/
theorem gaussianRegionalSemigroup_cut_error {κ : Type*} [Fintype κ] [Nonempty n]
    {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (p : ι → Matrix n n ℂ) (q : κ → Matrix n n ℂ)
    (hp : ∀ a, (p a).IsHermitian) (hq : ∀ a, (q a).IsHermitian) (t : ℝ) (ht : 0 ≤ t) :
    let L := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
    let M := (gaussianHeisenbergLinearMap hR q).toContinuousLinearMap
    ‖NormedSpace.exp (t•L) - NormedSpace.exp (t•M)‖ ≤ t*‖L-M‖ := by
  dsimp only
  exact regional_contractive_exp_sub_le (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
    (gaussianHeisenbergLinearMap hR q).toContinuousLinearMap t ht
    (fun s hs => gaussianRegionalSemigroup_norm_le hQ p hp s hs.1)
    (fun s hs => gaussianRegionalSemigroup_norm_le hR q hq s hs.1)

private theorem dExpEval_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (L : V →L[ℂ] V) (X : V) (s : ℝ) :
    HasDerivAt (fun u : ℝ => (exp (u • L)) X) (exp (s • L) (L X)) s := by
  let E := (ContinuousLinearMap.apply ℂ V X).restrictScalars ℝ
  have h₁ : HasFDerivAt (E : _ → _) E (exp (s • L)) := E.hasFDerivAt
  have h₂ := hasDerivAt_exp_smul_const L s
  exact h₁.comp_hasDerivAt s h₂

private theorem dExpEval_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (L : V →L[ℂ] V) (X : V) :
    (exp ((0:ℝ)•L)) X = X := by rw [zero_smul, NormedSpace.exp_zero]; rfl

set_option maxHeartbeats 450000 in
omit [DecidableEq ι] in
/-- Fixing one remote observable requires only small action of the
generator on that observable, not a bound on the full generator difference. -/
theorem gaussianRegionalSemigroup_remote_action [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) (X : Matrix n n ℂ) :
    ‖X - gaussianRegionalSemigroupCP hQ p hp t ht X‖ ≤ t*‖gaussianHeisenberg hQ p X‖ := by
  let L := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
  let f (s : ℝ) := NormedSpace.exp (s•L) X
  let D (s : ℝ) := NormedSpace.exp (s•L) (L X)
  have hd (s : ℝ) : HasDerivAt f (D s) s := dExpEval_deriv L X s
  have hb (s : ℝ) (hs : s ∈ Ico 0 t) : ‖D s‖ ≤ ‖gaussianHeisenberg hQ p X‖ := by
    change ‖NormedSpace.exp (s•L) (L X)‖ ≤ _
    calc
      _ ≤ ‖NormedSpace.exp (s•L)‖ * ‖L X‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1*‖L X‖ := mul_le_mul_of_nonneg_right (gaussianRegionalSemigroup_norm_le hQ p hp s hs.1) (norm_nonneg _)
      _ = _ := by rw [one_mul]; exact congrArg norm (gaussianHeisenbergLinearMap_apply hQ p hp X)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s ∈ Icc 0 t) => (hd s).hasDerivWithinAt) hb t ⟨ht,le_rfl⟩
  rw [norm_sub_rev]
  change ‖NormedSpace.exp (t•L) X - X‖ ≤ _
  have h0 : f 0 = X := dExpEval_zero L X
  rw [h0, sub_zero, mul_comm] at h
  exact h


omit [DecidableEq ι] in
/-- Outside fixing at cost linear in time and hence the physical cutoff rate.
The cut generator need only annihilate this particular test observable. -/
theorem gaussianRegionalSemigroup_remote_cut_action {κ : Type*} [Fintype κ] [Nonempty n]
    {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (p : ι → Matrix n n ℂ) (q : κ → Matrix n n ℂ)
    (hp : ∀ a, (p a).IsHermitian) (hq : ∀ a, (q a).IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) (X : Matrix n n ℂ) (hx : gaussianHeisenberg hR q X = 0) :
    let L := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
    let M := (gaussianHeisenbergLinearMap hR q).toContinuousLinearMap
    ‖X - gaussianRegionalSemigroupCP hQ p hp t ht X‖ ≤ t*‖L-M‖*‖X‖ := by
  let L := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
  let M := (gaussianHeisenbergLinearMap hR q).toContinuousLinearMap
  have hMx : M X = 0 := (gaussianHeisenbergLinearMap_apply hR q hq X).trans hx
  have hD : (L-M) X = gaussianHeisenberg hQ p X := by
    change L X - M X = _
    rw [hMx,sub_zero]; exact gaussianHeisenbergLinearMap_apply hQ p hp X
  calc
    _ ≤ t * ‖gaussianHeisenberg hQ p X‖ := gaussianRegionalSemigroup_remote_action hQ p hp t ht X
    _ = t * ‖(L-M) X‖ := by rw [hD]
    _ ≤ t * (‖L-M‖ * ‖X‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) ht
    _ = _ := (mul_assoc ..).symm

end TFIMCKG
