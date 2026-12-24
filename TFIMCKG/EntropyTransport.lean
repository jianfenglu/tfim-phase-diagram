module

public import TFIMCKG.EntropyDissipation
public import Mathlib.Tactic.NoncommRing

/-! Exact finite-matrix identities in the entropy transport proof, Appendix A §7.2–7.3. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix BigOperators Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {ι : Type*} [Fintype ι]

/-- The symmetric multiplier from the entropy transport. -/
def entropyTransportMultiplier (m Y : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (m * Y + Y * m)

/-- A Hermitian-Kraus sandwich map. The Hermiticity premises are used when interpreting
the summands as Kraus operators, not in the algebra of their commutator. -/
def entropyTransportSandwich (H : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a, H a * Y * H a

/-- The anti-Hermitian partner of a transport pair. -/
def entropyTransportPartner (m H : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (m * H - H * m)

omit [DecidableEq n] in
theorem entropyTransportPartner_conjTranspose {m H : Matrix n n ℂ}
    (hm : m.IsHermitian) (hH : H.IsHermitian) :
    (entropyTransportPartner m H)ᴴ = -entropyTransportPartner m H := by
  unfold entropyTransportPartner
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq, hm.eq,
    ← neg_sub (m * H) (H * m), smul_neg]
  congr 1
  simp

/-- Exact commutator-to-pair decomposition, Appendix A Eq. (7.1). -/
theorem entropyTransport_commutator_eq_sum_pairs (H : ι → Matrix n n ℂ)
    (m Y : Matrix n n ℂ) :
    entropyTransportSandwich H (entropyTransportMultiplier m Y) -
      entropyTransportMultiplier m (entropyTransportSandwich H Y) =
        ∑ a, (H a * Y * entropyTransportPartner m (H a) -
          entropyTransportPartner m (H a) * Y * H a) := by
  unfold entropyTransportSandwich entropyTransportMultiplier entropyTransportPartner
  simp only [Finset.mul_sum, Finset.sum_mul,
    Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_smul, smul_mul_assoc, ← smul_sub]
  congr 1
  noncomm_ring

/-- The modularly weighted transport commutator at the fourth root of a faithful state.
The unit (R) is the invertible fourth root in the application. -/
def entropyWeightedComm (R : (Matrix n n ℂ)ˣ) (B Y : Matrix n n ℂ) :
    Matrix n n ℂ :=
  ((R : Matrix n n ℂ) * B * (↑(R⁻¹) : Matrix n n ℂ)) * Y -
    Y * ((↑R⁻¹ : Matrix n n ℂ) * B * (R : Matrix n n ℂ))

/-- The weighted commutator annihilates the Gibbs vector `R * R`. -/
@[simp] theorem entropyWeightedComm_mul_self (R : (Matrix n n ℂ)ˣ) (B : Matrix n n ℂ) :
    entropyWeightedComm R B ((R : Matrix n n ℂ) * (R : Matrix n n ℂ)) = 0 := by
  unfold entropyWeightedComm
  have h₁ : (R : Matrix n n ℂ) * (↑R⁻¹ : Matrix n n ℂ) = 1 := R.val_inv
  have h₂ : (↑R⁻¹ : Matrix n n ℂ) * (R : Matrix n n ℂ) = 1 := R.inv_val
  rw [sub_eq_zero]
  calc
    _ = (R : Matrix n n ℂ) * B * (R : Matrix n n ℂ) := by
      rw [mul_assoc ((R : Matrix n n ℂ) * B), ← mul_assoc (↑R⁻¹ : Matrix n n ℂ),
        h₂, one_mul]
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc ((R : Matrix n n ℂ) * (R : Matrix n n ℂ)),
        mul_assoc (R : Matrix n n ℂ) (R : Matrix n n ℂ) (↑R⁻¹ : Matrix n n ℂ),
        h₁, mul_one]

/-- The expression `D(Y² ∥ Ω²)` used during square-root transport. For a Hermitian
normalized Y and a faithful normalized Ω² this is Umegaki relative entropy, with
zero eigenvalues of Y contributing zero to the trace. -/
def squaredTransportEntropy (Y Ω : Matrix n n ℂ) : ℝ :=
  let A := Y * Y
  let B := Ω * Ω
  (A * (cfc Real.log A - cfc Real.log B)).trace.re

private theorem trace_unitary_conjugation (U : ↥(unitary (Matrix n n ℂ)))
    (A : Matrix n n ℂ) :
    (((U : Matrix n n ℂ) * A) * (U : Matrix n n ℂ)ᴴ).trace = A.trace := by
  have h : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  rw [Matrix.trace_mul_comm, ← mul_assoc, h, one_mul]

/-- The simultaneous unitary rotation in the proof of Proposition 7.5 changes neither
the trial-state entropy nor the moving reference. Singular trial squares are allowed. -/
theorem squaredTransportEntropy_simultaneous_conjugation
    (U : ↥(unitary (Matrix n n ℂ))) {Y Ω : Matrix n n ℂ}
    (hY : Y.IsHermitian) (hΩ : Ω.IsHermitian) :
    squaredTransportEntropy
      ((U : Matrix n n ℂ) * Y * (U : Matrix n n ℂ)ᴴ)
      ((U : Matrix n n ℂ) * Ω * (U : Matrix n n ℂ)ᴴ) =
    squaredTransportEntropy Y Ω := by
  let φ := (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U).toStarAlgHom
  let V : Matrix n n ℂ := U
  have hφ (A : Matrix n n ℂ) : φ A = V * A * Vᴴ :=
    Unitary.conjStarAlgAut_apply (S := ℂ) U A
  have hc : Continuous φ := by
    change Continuous (fun A => φ A)
    simp only [hφ]
    fun_prop
  have hlog {A : Matrix n n ℂ} (hA : A.IsHermitian) :
      φ (cfc Real.log A) = cfc Real.log (φ A) := by
    have hf : ContinuousOn Real.log (spectrum ℝ A) := by
      rw [hA.spectrum_real_eq_range_eigenvalues]
      exact (Set.finite_range _).continuousOn _
    have hφA : IsSelfAdjoint (φ A) := by
      rw [isSelfAdjoint_iff, ← map_star, hA.isSelfAdjoint.star_eq]
    exact φ.map_cfc _ _ hf hc hA.isSelfAdjoint hφA
  have hYY : (Y * Y).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hY.eq]
  have hOO : (Ω * Ω).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hΩ.eq]
  change squaredTransportEntropy (φ Y) (φ Ω) = squaredTransportEntropy Y Ω
  dsimp only [squaredTransportEntropy]
  rw [← map_mul φ, ← map_mul φ, ← hlog hYY, ← hlog hOO, ← map_sub φ, ← map_mul φ, hφ]
  exact congrArg Complex.re (trace_unitary_conjugation U _)

/-- The unitary contribution to the Appendix A entropy derivative is exactly zero.
Neither regularity of the unitary path nor nonsingularity of Y is needed, since its
entropy contribution is identically constant. -/
theorem hasDerivWithinAt_squaredTransportEntropy_rotation
    (U : ℝ → ↥(unitary (Matrix n n ℂ))) {Y Ω : Matrix n n ℂ}
    (hY : Y.IsHermitian) (hΩ : Ω.IsHermitian) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun x => squaredTransportEntropy
      ((U x : Matrix n n ℂ) * Y * (U x : Matrix n n ℂ)ᴴ)
      ((U x : Matrix n n ℂ) * Ω * (U x : Matrix n n ℂ)ᴴ)) 0 s t := by
  simp only [squaredTransportEntropy_simultaneous_conjugation _ hY hΩ]
  exact hasDerivWithinAt_const _ _ _

/-- Hilbert–Schmidt norm squared, in finite unnormalized trace convention. -/
def entropyTransportHSquared (Y : Matrix n n ℂ) : ℝ := (Yᴴ * Y).trace.re

omit [DecidableEq n] in
private theorem entropyTransportHSquared_nonneg (A : Matrix n n ℂ) :
    0 ≤ entropyTransportHSquared A := by
  exact ((Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1)

omit [DecidableEq n] in
private theorem entropyTransportHSquared_sub_le (A B : Matrix n n ℂ) :
    entropyTransportHSquared (A - B) ≤ 2 * entropyTransportHSquared A +
      2 * entropyTransportHSquared B := by
  have hp : entropyTransportHSquared (A - B) + entropyTransportHSquared (A + B) =
      2 * entropyTransportHSquared A + 2 * entropyTransportHSquared B := by
    simp only [entropyTransportHSquared, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.trace_sub,
      Matrix.trace_add, Complex.add_re, Complex.sub_re]
    ring
  linarith [entropyTransportHSquared_nonneg (A + B)]

/-- The dimension-free algebraic column estimate of Appendix A Lemma 7.2:
one Kraus completeness identity controls the sum of the weighted commutator
squares. Here each `h a` denotes the already dressed left matrix. -/
theorem entropyTransport_sum_hsquared_sub_le_four
    (h : ι → Matrix n n ℂ) (hcomplete : (∑ a, (h a)ᴴ * h a) = 1) (Y : Matrix n n ℂ) :
    (∑ a, entropyTransportHSquared (h a * Y - Y * (h a)ᴴ)) ≤
      4 * entropyTransportHSquared Y := by
  have hL : (∑ a, entropyTransportHSquared (h a * Y)) = entropyTransportHSquared Y := by
    simp only [entropyTransportHSquared, Matrix.conjTranspose_mul, ← Complex.re_sum,
      ← Matrix.trace_sum]
    have hp (a : ι) : (Yᴴ * (h a)ᴴ) * (h a * Y) =
      Yᴴ * ((h a)ᴴ * h a) * Y := by simp only [mul_assoc]
    simp only [hp, ← Finset.mul_sum, ← Finset.sum_mul, hcomplete, mul_one]
  have hcycle (a : ι) :
      entropyTransportHSquared (Y * (h a)ᴴ) = ((Yᴴ * Y) * ((h a)ᴴ * h a)).trace.re := by
    rw [entropyTransportHSquared, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [mul_assoc]
    rw [Matrix.trace_mul_comm (h a)]
    simp only [mul_assoc]
  have hR : (∑ a, entropyTransportHSquared (Y * (h a)ᴴ)) = entropyTransportHSquared Y := by
    simp_rw [hcycle]
    simp only [entropyTransportHSquared, ← Complex.re_sum, ← Matrix.trace_sum,
      ← Finset.mul_sum, hcomplete, mul_one]
  calc
    _ ≤ ∑ a, (2 * entropyTransportHSquared (h a * Y) +
        2 * entropyTransportHSquared (Y * (h a)ᴴ)) :=
      Finset.sum_le_sum fun a _ => entropyTransportHSquared_sub_le _ _
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hL, hR]; ring

/-- The regional channel in its Kraus list, acting on observables. -/
def entropyKrausChannel (Γ : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    Matrix n n ℂ :=
  ∑ a, (Γ a)ᴴ * A * Γ a

/-- The exact remote-unitary commutator identity in Appendix A Lemma 7.2. It bounds
the column collectively: no factor depending on the number of Kraus operators
is introduced in this algebraic reduction. -/
theorem entropyKraus_sum_remote_commutator
    (Γ : ι → Matrix n n ℂ) (hunital : (∑ a, (Γ a)ᴴ * Γ a) = 1)
    (U : ↥(unitary (Matrix n n ℂ))) :
    let u : Matrix n n ℂ := U
    (∑ a, (Γ a * u - u * Γ a)ᴴ * (Γ a * u - u * Γ a)) =
      2 - uᴴ * entropyKrausChannel Γ u - (entropyKrausChannel Γ u)ᴴ * u := by
  let u : Matrix n n ℂ := U
  have hu : uᴴ * u = 1 := Unitary.coe_star_mul_self U
  dsimp only
  change (∑ a, (Γ a * u - u * Γ a)ᴴ * (Γ a * u - u * Γ a)) = 2 - uᴴ * entropyKrausChannel Γ u - (entropyKrausChannel Γ u)ᴴ * u
  have hterm (g : Matrix n n ℂ) :
      (g * u - u * g)ᴴ * (g * u - u * g) =
        uᴴ * (gᴴ * g) * u - uᴴ * (gᴴ * u * g) -
          (gᴴ * uᴴ * g) * u + gᴴ * g := by
    have h : gᴴ * uᴴ * u * g = gᴴ * g := by rw [mul_assoc gᴴ, hu, mul_one]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc
      _ = uᴴ * (gᴴ * g) * u - uᴴ * (gᴴ * u * g) -
          (gᴴ * uᴴ * g) * u + gᴴ * uᴴ * u * g := by noncomm_ring
      _ = _ := by rw [h]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hunital, mul_one, hu, ← Finset.mul_sum,
    ← Finset.sum_mul]
  unfold entropyKrausChannel
  have hc (g : Matrix n n ℂ) : (gᴴ * u * g)ᴴ = gᴴ * uᴴ * g := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [Matrix.conjTranspose_sum]
  simp_rw [hc]
  rw [← one_add_one_eq_two]
  abel

/-- On faithful square roots the transport trace expression is exactly the project's
normalized Umegaki entropy. -/
theorem squaredTransportEntropy_eq_umegakiEntropy
    (ρ σ : FaithfulDensityMatrix n) {Y Ω : Matrix n n ℂ}
    (hY : Y * Y = ρ.matrix) (hΩ : Ω * Ω = σ.matrix) :
    squaredTransportEntropy Y Ω = umegakiEntropy ρ σ := by
  simp only [squaredTransportEntropy, hY, hΩ, umegakiEntropy, matrixLog]

end TFIMCKG
