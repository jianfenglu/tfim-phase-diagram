module

public import TFIMCKG.NewResults.Erasure.Region
import TFIMCKG.ExteriorJointClock

/-! Exterior-only action at every seam, L5794–5797 and L5823–5825.
Recover the exact factorization of (L.4) from the full-density projection. -/

public section
namespace TFIMCKG
open NormedSpace
open scoped Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
  ContinuousFunctionalCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

theorem spinPrefix_exterior (S : Finset ι) (σ F : SpinCutMatrix ι) :
    ∃ V : SpinCutMatrix (SpinOutside S), spinPrefix S σ F = spinEmbedExterior S V := by
  let e := spinRegisterSplit S
  refine ⟨prefixMean (exteriorPartialTrace (exteriorRegisterReindex
    (e.trans (Equiv.prodComm _ _)) σ)) (exteriorRegisterReindex e F), ?_⟩
  apply (exteriorRegisterReindex e).injective
  exact (spinPrefix_split S σ F).trans (exteriorRegisterReindex_symm e _).symm

private theorem step_cancel {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℂ) (s : ℝ) : exp ((-s) • Q) * exp (s • Q) = 1 := by
  rw [← Complex.coe_smul, ← Complex.coe_smul s, ← exterior_exp_smul_add, Complex.ofReal_neg,
    neg_add_cancel, zero_smul, exp_zero]

/-- The positive scalar normalization is absorbed into the exterior
matrix. No positivity or invertibility of V is required. -/
theorem erasure_exterior_seam (Q : SpinCutMatrix ι) (hQ : Q.IsHermitian)
    (S : Finset ι) (F : SpinCutMatrix ι) (s : ℝ) :
    let σ := (gibbsDensity Q hQ).matrix
    let U := spinPrefix S σ F * σ^s
    ∃ V : SpinCutMatrix (SpinOutside S), U * exp (s • Q) = spinEmbedExterior S V := by
  intro σ U
  obtain ⟨V,hV⟩ := spinPrefix_exterior S σ F
  let c := Real.exp (-s * Real.log (partitionFunction Q))
  have hσ : σ^s * exp (s • Q) = c • (1 : SpinCutMatrix ι) := by
    rw [gibbsDensity_rpow_exp, Matrix.smul_mul, step_cancel]
  refine ⟨c • V, ?_⟩
  unfold U
  rw [mul_assoc, hσ, Matrix.mul_smul, mul_one, hV, LinearMapClass.map_smul_of_tower]

/-- A seam which acts only outside S is equivalently of the required
cut form on the right. The factor following the tensor is W⁻¹ in L5795. -/
theorem erasure_seam_to_cut (b : Boundary) (K g s : ℝ) (S : Finset (Site L))
    (U : SpinCutMatrix (Site L)) (V : SpinCutMatrix (SpinOutside S))
    (h : U * exp (s • hamiltonian L b K g) = spinEmbedExterior S V) :
    let Q := hamiltonian L b K g
    let Q₀ := Q - ∑ e ∈ spinCrossingBonds (bonds L b) S, cutBondTerm K e
    let θ := (gibbsDensity _ (regionalCompressedHamiltonian_hermitian b K g S)).matrix
    ∃ T : SpinCutMatrix (SpinOutside S),
      U = exteriorRegisterReindex (spinRegisterSplit S).symm ((θ^s) ⊗ₖ T) *
        (exp (s • Q₀) * exp ((-s) • Q)) := by
  intro Q Q₀ θ
  let e := spinRegisterSplit S
  have hQ₀ : Q₀.IsHermitian := hamiltonian_sub_cutBonds_isHermitian b K g _
  obtain ⟨C,hC,hsplit⟩ := erasure_cut_split b K g S
  let τ := (gibbsDensity _ hQ₀).matrix
  let ν := (gibbsDensity _ hC).matrix
  let c := Real.exp (-s * Real.log (partitionFunction Q₀))
  have hτ : exteriorRegisterReindex e (τ ^ s) = (θ^s) ⊗ₖ (ν^s) :=
    gibbsDensity_split_rpow e Q₀ _ C hQ₀ (regionalCompressedHamiltonian_hermitian b K g S) hC hsplit s
  have hV : exteriorRegisterReindex e (spinEmbedExterior S V) =
      (1 : SpinCutMatrix S) ⊗ₖ V := exteriorRegisterReindex_symm e ((1 : SpinCutMatrix S) ⊗ₖ V)
  have hcut : exp ((-s) • Q₀) = c⁻¹ • τ^s := by
    rw [gibbsDensity_rpow_exp]
    exact (inv_smul_smul₀ (Real.exp_pos _).ne' _).symm
  let T := c⁻¹ • (V * ν^s)
  have he : U * exp (s • Q) * exp ((-s) • Q₀) = exteriorRegisterReindex e.symm ((θ^s) ⊗ₖ T) := by
    apply (exteriorRegisterReindex e).injective
    change exteriorRegisterReindex e (_ * _ * _) = exteriorRegisterReindex e _
    rw [h, hcut, exteriorRegisterReindex_symm, Matrix.mul_smul, LinearMapClass.map_smul_of_tower,
      map_mul, hV, hτ, ← Matrix.mul_kronecker_mul, one_mul, Matrix.kronecker_smul]
  refine ⟨T, ?_⟩
  have hinv : exp (s • Q) * exp ((-s) • Q) = 1 := by
    simpa only [neg_neg] using step_cancel Q (-s)
  rw [← he, ← mul_assoc, mul_assoc (U * _), step_cancel, mul_one, mul_assoc, hinv, mul_one]

end TFIMCKG
