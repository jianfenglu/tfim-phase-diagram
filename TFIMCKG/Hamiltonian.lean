module

public import TFIMCKG.Geometry
public import TFIMCKG.SpinBasis
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! The exact finite-volume, zero longitudinal field Hamiltonian in Eq. (1). -/

@[expose] public section

namespace TFIMCKG

open scoped BigOperators Matrix

/-- Sum of the products of the spin eigenvalues along the unoriented bonds. -/
def bondSum {L : ℕ} (b : Boundary) (s : SpinConfig (Site L)) : ℝ :=
  ∑ e ∈ bonds L b, ∏ x ∈ e, spin (s x)

/-- Dimensionless Hamiltonian `-K Σ_(x,y) ZₓZᵧ - g Σₓ Xₓ`,
written in the same longitudinal spin basis as the Pauli proposals. -/
noncomputable def hamiltonian (L : ℕ) (b : Boundary) (K g : ℝ) :
    Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
  Matrix.diagonal (fun s => ((-K * bondSum b s : ℝ) : ℂ)) +
    ((-g : ℝ) : ℂ) • ∑ x : Site L, pauliX x

@[simp] theorem hamiltonian_zero_field_apply {L : ℕ} (b : Boundary) (K : ℝ)
    (s t : SpinConfig (Site L)) :
    hamiltonian L b K 0 t s = if t = s then ((-K * bondSum b s : ℝ) : ℂ) else 0 := by
  by_cases h : t = s
  · subst t
    simp [hamiltonian]
  · simp [hamiltonian, h]

theorem hamiltonian_isHermitian (L : ℕ) (b : Boundary) (K g : ℝ) :
    (hamiltonian L b K g).IsHermitian := by
  unfold hamiltonian
  apply Matrix.IsHermitian.add
  · apply Matrix.isHermitian_diagonal_of_self_adjoint
    unfold IsSelfAdjoint
    funext s
    simp
  · apply Matrix.IsHermitian.smul
    · generalize (Finset.univ : Finset (Site L)) = S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S hx ih =>
        rw [Finset.sum_insert hx]
        exact Matrix.IsHermitian.add (pauliX_conjTranspose x) ih
    · simp [IsSelfAdjoint]

end TFIMCKG
