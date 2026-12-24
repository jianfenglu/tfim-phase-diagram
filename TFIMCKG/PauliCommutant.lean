module

public import TFIMCKG.Gaussian

/-! The common commutant of the single-site Pauli proposals is scalar (§4.2).
This is an algebraic assertion, not by itself a primitivity assertion for the
Gaussian generator. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Longitudinal proposals distinguish every pair of different configurations. -/
theorem entry_eq_zero_of_commute_pauliZ
    (A : Matrix (SpinConfig ι) (SpinConfig ι) ℂ)
    (hZ : ∀ x, Commute A (pauliZ x)) {t s : SpinConfig ι} (hne : t ≠ s) :
    A t s = 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, t x ≠ s x := by
    by_contra! h
    exact hne (funext h)
  have hz : pauliZ x = Matrix.diagonal (fun r : SpinConfig ι => (spin (r x) : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [pauliZ, Matrix.diagonal, h]
  have h := congrArg (fun M : Matrix (SpinConfig ι) (SpinConfig ι) ℂ => M t s) (hZ x).eq
  simp only [hz, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hd : (spin (s x) : ℂ) - (spin (t x) : ℂ) ≠ 0 := by
    cases ha : s x <;> cases hb : t x <;> simp [ha, hb] at hx <;> norm_num [spin]
  exact (mul_eq_zero.mp (show A t s * ((spin (s x) : ℂ) - (spin (t x) : ℂ)) = 0 by
    rw [mul_sub, h, mul_comm (A t s), sub_self])).resolve_right hd

/-- Commutation with a single spin flip makes the two corresponding diagonal
entries equal. -/
theorem diagonal_flip_of_commute_pauliX
    (A : Matrix (SpinConfig ι) (SpinConfig ι) ℂ) (x : ι)
    (hx : Commute A (pauliX x)) (s : SpinConfig ι) :
    A (flip x s) (flip x s) = A s s := by
  classical
  have h := congrArg (fun M : Matrix (SpinConfig ι) (SpinConfig ι) ℂ => M (flip x s) s) hx.eq
  have hiff (j : SpinConfig ι) : flip x s = flip x j ↔ s = j := by
    constructor
    · intro e
      simpa using congrArg (flip x) e
    · rintro rfl
      rfl
  simpa [Matrix.mul_apply, pauliX, hiff, mul_ite, ite_mul] using h

/-- A function on the finite Boolean cube which is invariant under each single
coordinate flip is constant. This includes the empty set of sites. -/
theorem eq_of_flip_invariant {α : Type*} (f : SpinConfig ι → α)
    (hf : ∀ x s, f (flip x s) = f s) (s : SpinConfig ι) :
    f s = f (fun _ => false) := by
  classical
  let patch (F : Finset ι) : SpinConfig ι := fun x => if x ∈ F then s x else false
  have h (F : Finset ι) : f (patch F) = f (fun _ => false) := by
    induction F using Finset.induction_on with
    | empty => simp [patch]
    | @insert a F ha ih =>
      cases hv : s a with
      | false =>
        have hpatch : patch (insert a F) = patch F := by
          funext x
          by_cases hx : x = a
          · subst x
            simp [patch, ha, hv]
          · simp [patch, hx]
        rw [hpatch, ih]
      | true =>
        have hpatch : patch (insert a F) = flip a (patch F) := by
          funext x
          by_cases hx : x = a
          · subst x
            simp [patch, ha, hv]
          · simp [patch, hx, flip_apply_ne hx]
        rw [hpatch, hf, ih]
  simpa [patch] using h Finset.univ

/-- The commuting algebra of all single-site X and Z proposals on the full
spin Hilbert space consists only of scalar multiples of the identity. -/
theorem scalar_of_commute_pauliXZ (A : Matrix (SpinConfig ι) (SpinConfig ι) ℂ)
    (hX : ∀ x, Commute A (pauliX x)) (hZ : ∀ x, Commute A (pauliZ x)) :
    ∃ c : ℂ, A = c • (1 : Matrix (SpinConfig ι) (SpinConfig ι) ℂ) := by
  refine ⟨A (fun _ => false) (fun _ => false), ?_⟩
  ext t s
  by_cases h : t = s
  · subst t
    simpa [Matrix.smul_apply] using eq_of_flip_invariant
      (fun u => A u u) (fun x u => diagonal_flip_of_commute_pauliX A x (hX x) u) s
  · simp [Matrix.smul_apply, h, entry_eq_zero_of_commute_pauliZ A hZ h]

/-- Specialization to the manuscript's three-proposal family on the square spin space (either boundary condition). -/
theorem scalar_of_commute_pauliProposals (L : ℕ)
    (A : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ)
    (h : ∀ a, Commute A (pauliProposals L a)) :
    ∃ c : ℂ, A = c • (1 : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :=
  scalar_of_commute_pauliXZ A (fun x => h (x, 0)) (fun x => h (x, 2))

end TFIMCKG
