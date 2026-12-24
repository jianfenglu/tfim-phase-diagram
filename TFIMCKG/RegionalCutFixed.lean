module

public import TFIMCKG.RegionalDuhamel
public import TFIMCKG.SpinCutNorms

/-! Exact fixing of the exterior by a literal cut Gaussian CKG generator.
The Bohr functional calculus argument remains valid at degenerate energies. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- Every Bohr Schur multiplier preserves the joint commutant of its input
and its Hamiltonian. Degeneracy is handled at the eigenspace, not the
individual eigenvector, level. -/
theorem commute_bohrMultiplier_of_commute {Q A X : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (f : ℝ → ℂ) (hx : Commute X Q) (ha : Commute X A) :
    Commute X (bohrMultiplier hQ f A) := by
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  let d (B : Matrix n n ℂ) := Uᴴ * B * U
  let e (B : Matrix n n ℂ) := U * B * Uᴴ
  let E := hQ.eigenvalues
  let D := Matrix.diagonal fun i => (E i : ℂ)
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have hmul (B C) : d (B*C) = d B * d C := by simp only [d, mul_assoc, ← mul_assoc U Uᴴ _, hv, one_mul]
  have he (B) : e (d B) = B := by
    change U * (Uᴴ * B * U) * Uᴴ = B
    rw [← mul_assoc U, ← mul_assoc U, hv, one_mul, mul_assoc, hv, mul_one]
  have hd (B) : d (e B) = B := by
    change Uᴴ * (U * B * Uᴴ) * U = B
    rw [← mul_assoc Uᴴ, ← mul_assoc Uᴴ, hu, one_mul, mul_assoc, hu, mul_one]
  have hi : Function.Injective d := fun _ _ h => (he _).symm.trans ((congrArg e h).trans (he _))
  have hQd : d Q = D := by
    have hh : Q = e D := hQ.spectral_theorem
    rw [hh, hd]
  have heq (i j : n) (hn : E i ≠ E j) : d X i j = 0 := by
    have hh := congrArg d hx.eq
    rw [hmul, hmul, hQd] at hh
    have hvv := congrArg (fun B : Matrix n n ℂ => B i j) hh
    change (d X * D) i j = (D * d X) i j at hvv
    dsimp only [D] at hvv
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (d X i j)] at hvv
    by_contra hne
    exact hn (Complex.ofReal_injective (mul_right_cancel₀ hne hvv).symm)
  let T := Matrix.of fun i j => f (E i - E j) * d A i j
  have hdF : d (bohrMultiplier hQ f A) = T := hd T
  change X * _ = _ * X
  apply hi
  rw [hmul, hmul, hdF]
  have hab := congrArg d ha.eq
  rw [hmul, hmul] at hab
  ext i j
  have htermL (k : n) :
      d X i k * T k j = f (E i - E j) * (d X i k * d A k j) := by
    change d X i k * (f (E k - E j) * d A k j) = _
    by_cases h : E i = E k
    · rw [h]; ring
    · simp [heq i k h]
  have htermR (k : n) :
      T i k * d X k j = f (E i - E j) * (d A i k * d X k j) := by
    change (f (E i - E k) * d A i k) * d X k j = _
    by_cases h : E k = E j
    · rw [h]; ring
    · simp [heq k j h]
  have hij := congrArg (fun B : Matrix n n ℂ => B i j) hab
  simp only [Matrix.mul_apply] at hij ⊢
  simp_rw [htermL, htermR, ← Finset.mul_sum, hij]


open scoped Matrix.Norms.Operator in
/-- Commuting with the Hamiltonian and proposals annihilates the complete
Gaussian Heisenberg generator, including the coherent correction. -/
theorem gaussianHeisenberg_zero_of_commute {Q X : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (hx : Commute X Q) (hxp : ∀ a, Commute X (p a)) : gaussianHeisenberg hQ p X = 0 := by
  have hj (a : ι) (z : ℝ) : Commute X (gaussianJump Q (p a) z) := by
    rw [gaussianJump_eq_bohrMultiplier hQ]
    exact commute_bohrMultiplier_of_commute hQ _ hx (hxp a)
  have hj' (a : ι) (z : ℝ) : Commute X (gaussianJump Q (p a) z)ᴴ := by
    rw [gaussianJump_conjTranspose hQ, (hp a).eq]
    exact hj a (-z)
  have hrate : Commute X (gaussianRateOperator Q p) := by
    unfold gaussianRateOperator
    apply Commute.sum_right
    intro a _
    let C := (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X).toContinuousLinearMap
    have hF := integrable_weighted_gaussianJump hQ (p a) (fun J => Jᴴ * J) (by fun_prop)
    let F (z : ℝ) := gaussianWeight z • ((gaussianJump Q (p a) z)ᴴ * gaussianJump Q (p a) z)
    change X * (∫ z, F z) = (∫ z, F z) * X
    apply sub_eq_zero.mp
    change C (∫ z, F z) = 0
    have hc (z : ℝ) : C (F z) = 0 :=
      sub_eq_zero.mpr (((hj' a z).mul_right (hj a z)).smul_right (gaussianWeight z)).eq
    have hcomm : (∫ z, C (F z)) = C (∫ z, F z) := C.integral_comp_comm hF
    rw [← hcomm]
    simp only [hc, integral_zero]
  have hCo : Commute X (gaussianCoherent hQ p) :=
    (commute_bohrMultiplier_of_commute hQ _ hx hrate).smul_right _
  have hd (a : ι) (z : ℝ) : heisenbergJumpDissipator (gaussianJump Q (p a) z) X = 0 := by
    let J := gaussianJump Q (p a) z
    have h₁ : Jᴴ * X * J = Jᴴ * J * X := by rw [mul_assoc, (hj a z).eq, ← mul_assoc]
    have h₂ : X * (Jᴴ*J) = Jᴴ*J*X := ((hj' a z).mul_right (hj a z)).eq
    change Jᴴ * X * J - (1/2 : ℂ) • (Jᴴ * J * X + X * (Jᴴ * J)) = 0
    rw [h₁, h₂, ← two_smul ℂ, smul_smul]
    norm_num
  simp only [gaussianHeisenberg, ← hCo.eq, sub_self, smul_zero, hd, integral_zero,
    Finset.sum_const_zero, add_zero]

open scoped Matrix.Norms.L2Operator CStarAlgebra ComplexOrder MatrixOrder in
/-- An observable supported outside the cut region is individually fixed,
for every finite nonnegative time, by the actual cut semigroup. -/
theorem gaussianRegional_cut_fixes_disjoint
    {s : Type*} [Fintype s] [DecidableEq s] {S T : Set s} (hd : Disjoint T S)
    {Q X : SpinCutMatrix s} (hQ : Q.IsHermitian) (hQS : Q ∈ spinCutAlgebra S)
    (p : ι → SpinCutMatrix s) (hp : ∀ a, (p a).IsHermitian) (hps : ∀ a, p a ∈ spinCutAlgebra S)
    (hX : X ∈ spinCutAlgebra T) (t : ℝ) (ht : 0 ≤ t) :
    gaussianRegionalSemigroupCP hQ p hp t ht X = X := by
  have hzero := gaussianHeisenberg_zero_of_commute hQ p hp
    (commute_of_spinCutAlgebra_disjoint hd hX hQS)
    (fun a => commute_of_spinCutAlgebra_disjoint hd hX (hps a))
  have h := gaussianRegionalSemigroup_remote_action hQ p hp t ht X
  rw [hzero, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
  exact h.symm


open scoped Matrix.Norms.L2Operator CStarAlgebra ComplexOrder MatrixOrder in
/-- Actual 2D TFIM: all three Pauli proposals at every site of B, cut
Hamiltonian on S with B ⊆ S. The remaining estimate is purely the physical
induced-operator-norm difference of the two concrete generators. -/
theorem tfimRegional_remote_cut_action (L : ℕ) (b : Boundary) (K g : ℝ)
    (B S : Finset (Site L)) (hBS : B ⊆ S)
    (T : Set (Site L)) (hd : Disjoint T (S : Set (Site L)))
    (X : SpinCutMatrix (Site L)) (hX : X ∈ spinCutAlgebra T)
    (t : ℝ) (ht : 0 ≤ t) :
    let p := fun a : B × Fin 3 => pauliProposals L (a.1.1,a.2)
    let M := (gaussianHeisenbergLinearMap (hamiltonian_isHermitian L b K g) p).toContinuousLinearMap
    let N := (gaussianHeisenbergLinearMap (isHermitian_spinInteriorHamiltonian (bonds L b) S K g) p).toContinuousLinearMap
    ‖X - tfimRegionalSemigroupCP L b K g B t ht X‖ ≤ t * ‖M - N‖ * ‖X‖ := by
  let p := fun a : B × Fin 3 => pauliProposals L (a.1.1,a.2)
  have hp (a : B × Fin 3) : (p a).IsHermitian := pauliProposals_isHermitian L _
  have hs (a : B × Fin 3) : p a ∈ spinCutAlgebra (S : Set (Site L)) := by
    obtain ⟨x,k⟩ := a
    fin_cases k
    · exact pauliX_mem_spinCutAlgebra (hBS x.2)
    · exact pauliY_mem_spinCutAlgebra (hBS x.2)
    · exact pauliZ_mem_spinCutAlgebra (hBS x.2)
  apply gaussianRegionalSemigroup_remote_cut_action _ _ p p hp hp
  exact gaussianHeisenberg_zero_of_commute _ p hp
    (commute_of_spinCutAlgebra_disjoint hd hX (spinInterior_mem _ _ _ _))
    (fun a => commute_of_spinCutAlgebra_disjoint hd hX (hs a))

end TFIMCKG
