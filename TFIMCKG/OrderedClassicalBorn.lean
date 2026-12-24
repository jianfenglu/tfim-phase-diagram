module

public import TFIMCKG.OrderedEdwardsSokal
public import TFIMCKG.OrderedWitnessGibbs
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exact time-zero Born probabilities at the classical intercept. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped BigOperators Classical
open scoped Matrix

/-- The ordered spatial edge carrier is exactly the bond set of the
Hamiltonian, without an extra orientation multiplicity. -/
theorem fkSpatialSpinWeight_eq_boltzmann (L : ℕ) (b : Boundary) (K : ℝ)
    (s : SpinConfig (Site L)) :
    fkSpinWeight
        (fun e : {e // e ∈ bonds L b} => (fkSpatialEdgePair e).1)
        (fun e => (fkSpatialEdgePair e).2) (fun _ => K) s =
      Real.exp (K * bondSum b s) := by
  classical
  unfold fkSpinWeight
  rw [← Real.exp_sum]
  congr 1
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  unfold bondSum
  rw [Finset.univ_eq_attach (bonds L b),
    ← Finset.sum_attach (bonds L b) (fun e => ∏ x ∈ e, spin (s x))]
  apply Finset.sum_congr rfl
  intro e _
  have hne : (fkSpatialEdgePair e).1 ≠ (fkSpatialEdgePair e).2 :=
    (fkSpatialEdge_ends e).choose_spec.choose_spec.1
  symm
  rw [fkSpatialEdgePair_unordered e, Finset.prod_pair hne]

private theorem classical_gibbsWeight_eq_diag (L : ℕ) (b : Boundary) (K : ℝ) :
    gibbsWeight (hamiltonian L b K 0) =
      Matrix.diagonal (fun s => (Real.exp (K * bondSum b s) : ℂ)) := by
  have hd : -hamiltonian L b K 0 =
      Matrix.diagonal (fun s => ((K * bondSum b s : ℝ) : ℂ)) := by
    ext i j
    rw [Matrix.neg_apply, hamiltonian_zero_field_apply, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h]
  rw [gibbsWeight, hd, Matrix.exp_diagonal]
  congr 1
  ext s
  rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  exact (Complex.ofReal_exp (K * bondSum b s)).symm

/-- Exact Born-to-classical Ising interface at (g=0). For (g>0) this
formula is replaced by a time-slice marginal and requires a Trotter limit. -/
theorem orderedGibbsMass_classical_eq_spinWeight (L : ℕ) (b : Boundary) (K : ℝ)
    (s : SpinConfig (Site L)) :
    orderedGibbsMass (hamiltonian L b K 0) (hamiltonian_isHermitian L b K 0) s =
      Real.exp (K * bondSum b s) / ∑ z : SpinConfig (Site L), Real.exp (K * bondSum b z) := by
  classical
  have hz : partitionFunction (hamiltonian L b K 0) =
      ∑ z : SpinConfig (Site L), Real.exp (K * bondSum b z) := by
    rw [partitionFunction, classical_gibbsWeight_eq_diag, Matrix.trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]
  unfold orderedGibbsMass gibbsState
  rw [classical_gibbsWeight_eq_diag, hz]
  rw [Matrix.smul_apply, Matrix.diagonal_apply_eq, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.ofReal_re, div_eq_mul_inv, mul_comm]

/-- Normalized finite joint spin expectation, with any observable selected
on the actual spin assignment rather than the set of clusters. -/
def fkJointSpinAverage {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (J : E → ℝ) (F : (V → Bool) → ℝ) : ℝ :=
  (∑ s, ∑ ω : E → Bool, F s * fkJointWeight src dst J ω s) /
    (∑ s, ∑ ω : E → Bool, fkJointWeight src dst J ω s)

/-- The true Gibbs Born expectation at (g=0) equals the finite normalized
Edwards–Sokal joint expectation for any spin observable. -/
theorem orderedGibbsBornExpectation_classical_eq_fkJoint
    (L : ℕ) (b : Boundary) (K : ℝ) (F : SpinConfig (Site L) → ℝ) :
    (∑ s, F s * orderedGibbsMass
        (hamiltonian L b K 0) (hamiltonian_isHermitian L b K 0) s) =
      fkJointSpinAverage
        (fun e : {e // e ∈ bonds L b} => (fkSpatialEdgePair e).1)
        (fun e => (fkSpatialEdgePair e).2) (fun _ => K) F := by
  let src : {e // e ∈ bonds L b} → Site L := fun e => (fkSpatialEdgePair e).1
  let dst : {e // e ∈ bonds L b} → Site L := fun e => (fkSpatialEdgePair e).2
  let J : {e // e ∈ bonds L b} → ℝ := fun _ => K
  have hfk (s : SpinConfig (Site L)) :
      fkSpinWeight src dst J s = Real.exp (K * bondSum b s) :=
    fkSpatialSpinWeight_eq_boltzmann L b K s
  calc
    _ = (∑ s, F s * fkSpinWeight src dst J s) / (∑ s, fkSpinWeight src dst J s) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s hs
      rw [mul_div_assoc, orderedGibbsMass_classical_eq_spinWeight L b K,
        hfk, show (∑ z, fkSpinWeight src dst J z) =
          (∑ z : SpinConfig (Site L), Real.exp (K * bondSum b z)) from
            Finset.sum_congr rfl (fun z _ => hfk z)]
    _ = fkJointSpinAverage src dst J F := by
      unfold fkJointSpinAverage
      convert fkSpinExpectation_eq_joint src dst J F using 2 <;>
        apply Finset.sum_congr (by ext i; simp) <;> intro i hi <;> rfl


/-- At (g=0), the bad probability used in the ordered Rayleigh bound
is exactly the joint-law expectation of the bad spin indicator. -/
theorem orderedGibbsBadMass_classical_eq_fkJoint (L : ℕ) (b : Boundary) (K : ℝ)
    (good : Set (SpinConfig (Site L))) :
    orderedGibbsBadMass (hamiltonian L b K 0) (hamiltonian_isHermitian L b K 0) good =
      fkJointSpinAverage
        (fun e : {e // e ∈ bonds L b} => (fkSpatialEdgePair e).1)
        (fun e => (fkSpatialEdgePair e).2) (fun _ => K) (orderedWitnessBadIndicator good) := by
  rw [← orderedGibbsBornExpectation_classical_eq_fkJoint L b K]
  unfold orderedGibbsBadMass
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s ∈ good <;> simp [orderedWitnessBadIndicator, h]

end TFIMCKG
