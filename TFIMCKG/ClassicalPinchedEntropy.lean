module
public import TFIMCKG.EntropyKlein
public import TFIMCKG.OrderedClassicalBorn

/-! Faithful pinching and the relative-entropy chain rule at a diagonal
reference. The statements use the actual unsymmetrized Umegaki entropy. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

def fullPinchDensity (ρ : FaithfulDensityMatrix n) : FaithfulDensityMatrix n where
  matrix := Matrix.diagonal (fun i => ρ.matrix i i)
  posDef := Matrix.PosDef.diagonal (fun _ => ρ.posDef.diag_pos)
  trace_one := by rw [Matrix.trace_diagonal]; exact ρ.trace_one

def positiveDiagonalDensity (f : n → ℝ) (hf : ∀ i, 0 < f i) (h1 : ∑ i, f i = 1) :
    FaithfulDensityMatrix n where
  matrix := Matrix.diagonal (fun i => (f i : ℂ))
  posDef := Matrix.PosDef.diagonal (fun i => (Complex.pos_iff).mpr ⟨hf i, rfl⟩)
  trace_one := by rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, h1, Complex.ofReal_one]

theorem pd_log_real_diagonal (p : n → ℝ) {A : Matrix n n ℂ} (hA : A.PosDef)
    (hp : A = Matrix.diagonal (fun i => (p i : ℂ))) :
    matrixLog A hA = Matrix.diagonal (fun i => (Real.log (p i) : ℂ)) := by
  let H := hA.isHermitian
  let U : Matrix n n ℂ := H.eigenvectorUnitary
  let E : Matrix n n ℂ := Matrix.diagonal (fun i => (H.eigenvalues i : ℂ))
  let M : Matrix n n ℂ := Matrix.diagonal (fun i => (Real.log (p i) : ℂ))
  let F : Matrix n n ℂ := Matrix.diagonal (fun i => (Real.log (H.eigenvalues i) : ℂ))
  have hl : Uᴴ * U = 1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
  have hr : U * Uᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have hdec : A = U * E * Uᴴ := H.spectral_theorem
  have hu : A * U = U * E := by rw [hdec, mul_assoc (U*E),hl,mul_one]
  have hint : M * U = U * F := by
    ext a i
    simp only [M,F, Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases h : U a i = 0
    · simp [h]
    have he := congrFun (congrFun hu a) i
    rw [hp, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    have he' : ((p a : ℂ)-(H.eigenvalues i : ℂ))*U a i = 0 := by
      rw [sub_mul,he,mul_comm (U a i),sub_self]
    have he'' : p a = H.eigenvalues i := by
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_right h)
    rw [he'', mul_comm]
  change matrixLog A hA = M
  rw [matrixLog_eq_spectral, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  change U * F * Uᴴ = M
  rw [← hint,mul_assoc,hr,mul_one]

omit [DecidableEq n] in
private theorem entropy_diag_real (ρ : FaithfulDensityMatrix n) (i : n) :
    (ρ.matrix i i).re = ρ.matrix i i := by
  apply Complex.ext <;> simp [show (ρ.matrix i i).im = 0 from (Complex.pos_iff.mp ρ.posDef.diag_pos).2.symm]

theorem fullPinch_matrix_eq (ρ : FaithfulDensityMatrix n) :
    (fullPinchDensity ρ).matrix = Matrix.diagonal (fun i => ((ρ.matrix i i).re : ℂ)) := by
  change Matrix.diagonal (fun i => ρ.matrix i i) = _
  apply congrArg Matrix.diagonal
  funext i
  exact (entropy_diag_real ρ i).symm

private theorem pinch_trace_diagonal (ρ : FaithfulDensityMatrix n) (f : n → ℂ) :
    (ρ.matrix * Matrix.diagonal f).trace =
    ((fullPinchDensity ρ).matrix * Matrix.diagonal f).trace := by
  simp [Matrix.trace, Matrix.mul_diagonal, fullPinchDensity]

theorem fullPinch_relative_entropy_chain (ρ σ : FaithfulDensityMatrix n)
    (p : n → ℝ) (hp : σ.matrix = Matrix.diagonal (fun i => (p i : ℂ))) :
    umegakiEntropy ρ σ = umegakiEntropy ρ (fullPinchDensity ρ) +
      umegakiEntropy (fullPinchDensity ρ) σ := by
  let τ := fullPinchDensity ρ
  have hlogτ := pd_log_real_diagonal _ τ.posDef (fullPinch_matrix_eq ρ)
  have hlogσ := pd_log_real_diagonal _ σ.posDef hp
  change umegakiEntropy ρ σ = umegakiEntropy ρ τ + umegakiEntropy τ σ
  simp only [umegakiEntropy, mul_sub, Matrix.trace_sub, Complex.sub_re, hlogσ, hlogτ]
  rw [pinch_trace_diagonal ρ (fun i => (Real.log (p i) : ℂ)),
      pinch_trace_diagonal ρ (fun i => (Real.log ((ρ.matrix i i).re) : ℂ))]
  dsimp only [τ]
  ring

theorem diagonal_relative_entropy_eq (ρ σ : FaithfulDensityMatrix n) (p q : n → ℝ)
    (hp : ρ.matrix = Matrix.diagonal (fun i => (p i : ℂ)))
    (hq : σ.matrix = Matrix.diagonal (fun i => (q i : ℂ))) :
    umegakiEntropy ρ σ = ∑ i, p i * (Real.log (p i) - Real.log (q i)) := by
  rw [umegakiEntropy, pd_log_real_diagonal _ ρ.posDef hp,
    pd_log_real_diagonal _ σ.posDef hq, hp, Matrix.diagonal_sub,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

end TFIMCKG

