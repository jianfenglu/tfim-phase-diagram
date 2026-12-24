module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.NormNum

/-! Finite spin configurations and entries of the single-site Pauli matrices. -/

@[expose] public section

namespace TFIMCKG

open scoped Matrix

variable {ι : Type*} [DecidableEq ι]

/-- The computational spin basis, with `true` corresponding to the +1 eigenstate. -/
abbrev SpinConfig (ι : Type*) := ι → Bool

/-- Flip the longitudinal spin at one site and leave every other spin unchanged. -/
def flip (x : ι) (s : SpinConfig ι) : SpinConfig ι :=
  Function.update s x (!s x)

/-- The longitudinal eigenvalue on a computational basis spin. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem flip_apply_same (x : ι) (s : SpinConfig ι) :
    flip x s x = !s x := by simp [flip]

theorem flip_apply_ne {x y : ι} (h : y ≠ x) (s : SpinConfig ι) :
    flip x s y = s y := by simp [flip, h]

@[simp] theorem flip_flip (x : ι) (s : SpinConfig ι) : flip x (flip x s) = s := by
  funext y
  by_cases h : y = x
  · subst y
    simp
  · simp only [flip_apply_ne h]

theorem flip_ne_self (x : ι) (s : SpinConfig ι) : flip x s ≠ s := by
  intro h
  have h' := congrFun h x
  simp at h'

@[simp] theorem spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> norm_num [spin]

theorem eq_flip_iff {x : ι} {s t : SpinConfig ι} : t = flip x s ↔ s = flip x t := by
  constructor <;> intro h <;> rw [h, flip_flip]

variable [Fintype ι]

/-- The matrix of the Pauli X proposal at site `x`, in the longitudinal basis. -/
def pauliX (x : ι) : Matrix (SpinConfig ι) (SpinConfig ι) ℂ :=
  fun t s => if t = flip x s then 1 else 0

/-- The matrix of the Pauli Y proposal at site `x`, with `Y|+⟩ = i|-⟩`. -/
def pauliY (x : ι) : Matrix (SpinConfig ι) (SpinConfig ι) ℂ :=
  fun t s => if t = flip x s then Complex.I * (spin (s x) : ℂ) else 0

/-- The matrix of the longitudinal Pauli Z proposal at site `x`. -/
def pauliZ (x : ι) : Matrix (SpinConfig ι) (SpinConfig ι) ℂ :=
  fun t s => if t = s then (spin (s x) : ℂ) else 0

theorem pauliX_conjTranspose (x : ι) : (pauliX x)ᴴ = pauliX x := by
  apply Matrix.ext
  intro t s
  by_cases h : t = flip x s
  · simp only [Matrix.conjTranspose_apply, pauliX, ite_eq_left h, ite_eq_left (eq_flip_iff.mp h), star_one]
  · have hs : ¬ s = flip x t := fun hs => h (eq_flip_iff.mpr hs)
    simp [Matrix.conjTranspose_apply, pauliX, h, hs]

theorem pauliY_conjTranspose (x : ι) : (pauliY x)ᴴ = pauliY x := by
  apply Matrix.ext
  intro t s
  by_cases h : t = flip x s
  · have hs : s = flip x t := eq_flip_iff.mp h
    simp only [Matrix.conjTranspose_apply, pauliY, ite_eq_left h, ite_eq_left hs]
    have hx : t x = !(s x) := congrFun h x |>.trans (flip_apply_same x s)
    rw [hx, spin_not]
    simp
  · have hs : ¬ s = flip x t := fun hs => h (eq_flip_iff.mpr hs)
    simp [Matrix.conjTranspose_apply, pauliY, h, hs]

omit [DecidableEq ι] in
theorem pauliZ_conjTranspose (x : ι) : (pauliZ x)ᴴ = pauliZ x := by
  apply Matrix.ext
  intro t s
  by_cases h : t = s
  · subst t
    simp [Matrix.conjTranspose_apply, pauliZ]
  · simp [Matrix.conjTranspose_apply, pauliZ, h, Ne.symm h]

end TFIMCKG
