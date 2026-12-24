module
public import TFIMCKG.ClassicalBohrEntries

/-! Monomial Gaussian jumps. These elementary identities are valid for any
involutive permutation, so in particular for each single-site physical flip. -/

@[expose] public noncomputable section

namespace TFIMCKG
open scoped Matrix BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n]

def classicalMonomial (p : n → n) (v : n → ℂ) : Matrix n n ℂ :=
  fun i j => if i = p j then v j else 0

theorem classicalMonomial_right (p : n → n) (v : n → ℂ) (A : Matrix n n ℂ) (i j : n) :
    (A * classicalMonomial p v) i j = A i (p j) * v j := by
  classical
  simp [Matrix.mul_apply, classicalMonomial, mul_ite]

theorem classicalMonomial_left (p : n → n) (hp : Function.Involutive p) (v : n → ℂ)
    (A : Matrix n n ℂ) (i j : n) :
    (classicalMonomial p v * A) i j = v (p i) * A (p i) j := by
  classical
  have he (k : n) : i = p k ↔ k = p i := by
    constructor
    · intro h; rw [h, hp k]
    · intro h; rw [h, hp i]
  simp [Matrix.mul_apply, classicalMonomial, he, ite_mul]

omit [Fintype n] in
theorem classicalMonomial_star (p : n → n) (hp : Function.Involutive p) (v : n → ℂ) :
    (classicalMonomial p v)ᴴ = classicalMonomial p (fun i => star (v (p i))) := by
  ext i j
  by_cases h : i = p j
  · subst i; simp [Matrix.conjTranspose_apply, classicalMonomial, hp j]
  · have h' : ¬ j = p i := by intro hj; apply h; rw [hj, hp i]
    simp [Matrix.conjTranspose_apply, classicalMonomial, h, h']

theorem classicalMonomial_loss (p : n → n) (hp : Function.Involutive p) (v : n → ℂ) :
    (classicalMonomial p v)ᴴ * classicalMonomial p v =
    Matrix.diagonal (fun i => star (v i) * v i) := by
  ext i j
  rw [classicalMonomial_right, Matrix.conjTranspose_apply]
  by_cases h : i = j
  · subst i; simp [classicalMonomial]
  · have h' : p j ≠ p i := fun hji => h ((hp.injective hji).symm)
    simp [classicalMonomial, h, h']

theorem classicalMonomial_gain (p : n → n) (hp : Function.Involutive p) (v : n → ℂ)
    (A : Matrix n n ℂ) (i j : n) :
    (classicalMonomial p v * A * (classicalMonomial p v)ᴴ) i j =
    v (p i) * A (p i) (p j) * star (v (p j)) := by
  rw [classicalMonomial_star p hp, classicalMonomial_right, classicalMonomial_left p hp]

theorem gaussianJump_classicalMonomial {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (e : n → ℝ) (hdiag : Q = Matrix.diagonal (fun a => (e a : ℂ)))
    (p : n → n) (v : n → ℂ) (z : ℝ) :
    gaussianJump Q (classicalMonomial p v) z = classicalMonomial p
      (fun j => (gaussianNormalization : ℂ) * (Real.sqrt Real.pi : ℂ) *
        (Real.exp (-((e (p j)-e j-z)^2)/4) : ℂ) * v j) := by
  ext i j
  rw [gaussianJump_diagonal_entry hQ e hdiag]
  by_cases h : i = p j <;> simp [classicalMonomial,h]

/-- Exact Gaussian amplitude with manuscript Fourier normalisation. -/
def classicalGaussAmplitude (ω z : ℝ) : ℝ :=
  gaussianNormalization * Real.sqrt Real.pi * Real.exp (-((ω-z)^2)/4)

theorem gaussianJump_classicalMonomial_real {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (e : n → ℝ) (hdiag : Q = Matrix.diagonal (fun a => (e a : ℂ)))
    (p : n → n) (v : n → ℂ) (z : ℝ) :
    gaussianJump Q (classicalMonomial p v) z = classicalMonomial p
      (fun j => (classicalGaussAmplitude (e (p j)-e j) z : ℂ) * v j) := by
  simpa [classicalGaussAmplitude] using gaussianJump_classicalMonomial hQ e hdiag p v z

end TFIMCKG

