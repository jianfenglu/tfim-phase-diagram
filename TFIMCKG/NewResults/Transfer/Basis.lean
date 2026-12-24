module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Normalized finite transfer spectrum

Appendix I.1 (p. 107, L4526–4531) and K.3.2 (pp. 148–149, L5593–5607).
The Perron term is displayed separately. The other terms use the original
index type, with a zero mode and zero ratio at the removed index.
-/

public section

namespace TFIMCKG

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A positive unit Perron vector and the spectral expansions of the matrix
entries and trace. The entry formula includes power zero, while the trace
formula starts at one because the removed index would contribute `0 ^ 0`. -/
structure TransferSpectrum (T : Matrix X X ℝ) where
  root : ℝ
  vec : X → ℝ
  ratio : X → ℝ
  mode : X → X → ℝ
  root_pos : 0 < root
  vec_pos : ∀ i, 0 < vec i
  unit : ∑ i, vec i ^ 2 = 1
  eigen : T.mulVec vec = root • vec
  ratio_mem : ∀ i, 0 ≤ ratio i ∧ ratio i < 1
  power : ∀ (n : ℕ) (x y : X), (T ^ n) x y =
    root ^ n * (vec x * vec y + ∑ i, mode i x * mode i y * ratio i ^ n)
  trace : ∀ n : ℕ, 1 ≤ n → (T ^ n).trace = root ^ n * (1 + ∑ i, ratio i ^ n)

end TFIMCKG
