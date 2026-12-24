module
public import TFIMCKG.RegionalHaarLocalization
public import Mathlib.Analysis.CStarAlgebra.Hom

/-! Haar localization for a bipartition presented by an arbitrary
computational-basis equivalence, without changing the Kraus index. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators CStarAlgebra Kronecker

variable {n m ι i o : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype ι] [Fintype i] [DecidableEq i] [Fintype o] [DecidableEq o]

/-- Simultaneous reindexing as a norm-preserving matrix star algebra equivalence. -/
def regionalMatrixReindex (e : n ≃ m) : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix m m ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ e with
    map_star' := fun _ => rfl
    map_smul' := fun _ _ => rfl }

@[simp] theorem norm_regionalMatrixReindex (e : n ≃ m) (A : Matrix n n ℂ) :
    ‖regionalMatrixReindex e A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (regionalMatrixReindex e) (regionalMatrixReindex e).injective A

omit [DecidableEq n] in
private theorem rGram (Γ : ι → Matrix n n ℂ) :
    (regionalKrausColumn Γ)ᴴ * regionalKrausColumn Γ = ∑ a, (Γ a)ᴴ * Γ a := by
  ext i j
  simp [regionalKrausColumn, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply]

private theorem rStar (e : n ≃ m) (X : Matrix n n ℂ) :
    regionalMatrixReindex e Xᴴ = (regionalMatrixReindex e X)ᴴ := rfl

private theorem rGramReindex (e : n ≃ m) (Γ : ι → Matrix n n ℂ) :
    regionalMatrixReindex e (∑ a, (Γ a)ᴴ * Γ a) =
      ∑ a, (regionalMatrixReindex e (Γ a))ᴴ * regionalMatrixReindex e (Γ a) := by
  simp only [map_sum,map_mul,rStar]

theorem norm_reindexedKrausColumn (e : n ≃ m) (Γ : ι → Matrix n n ℂ) :
    ‖regionalKrausColumn (fun a => regionalMatrixReindex e (Γ a))‖ = ‖regionalKrausColumn Γ‖ := by
  have h : ‖regionalKrausColumn (fun a => regionalMatrixReindex e (Γ a))‖^2 =
      ‖regionalKrausColumn Γ‖^2 := by
    rw [pow_two,pow_two,← Matrix.l2_opNorm_conjTranspose_mul_self,← Matrix.l2_opNorm_conjTranspose_mul_self,
      rGram,rGram,← rGramReindex,norm_regionalMatrixReindex]
  nlinarith [norm_nonneg (regionalKrausColumn Γ), norm_nonneg (regionalKrausColumn (fun a => regionalMatrixReindex e (Γ a)))]

private theorem rChannelReindex (e : n ≃ m) (Γ : ι → Matrix n n ℂ) (X : Matrix n n ℂ) :
    regionalMatrixReindex e (entropyKrausChannel Γ X) =
      entropyKrausChannel (fun a => regionalMatrixReindex e (Γ a)) (regionalMatrixReindex e X) := by
  simp only [entropyKrausChannel,map_sum,map_mul,rStar]

/-- A collective spectral-norm estimate for the original-basis Kraus column:
approximants are explicitly interior matrices tensored with the identity
and then put back into the given spin basis. -/
theorem regionalKraus_exists_split_column [Nonempty o] (e : n ≃ i × o)
    (Γ : ι → Matrix n n ℂ) (hu : (∑ a, (Γ a)ᴴ*Γ a) = 1)
    (ε : ℝ) (he : ∀ u : ↥(unitary (Matrix o o ℂ)),
      let v := (regionalMatrixReindex e).symm ((1 : Matrix i i ℂ) ⊗ₖ (u : Matrix o o ℂ))
      ‖v - entropyKrausChannel Γ v‖ ≤ ε) :
    ∃ B : ι → Matrix i i ℂ, ‖regionalKrausColumn
      (fun a => Γ a - (regionalMatrixReindex e).symm (B a ⊗ₖ (1 : Matrix o o ℂ)))‖ ≤ Real.sqrt (2*ε) := by
  let E := regionalMatrixReindex e
  let G (a : ι) := E (Γ a)
  have hG : (∑ a, (G a)ᴴ*G a) = 1 := by
    rw [← rGramReindex e Γ, hu, map_one]
  have hh (u : ↥(unitary (Matrix o o ℂ))) :
      let w := (1 : Matrix i i ℂ) ⊗ₖ (u : Matrix o o ℂ)
      ‖w - entropyKrausChannel G w‖ ≤ ε := by
    let w := (1 : Matrix i i ℂ) ⊗ₖ (u : Matrix o o ℂ)
    let v := E.symm w
    have hv : E v = w := E.apply_symm_apply w
    have h1 := he u
    change ‖v-entropyKrausChannel Γ v‖ ≤ ε at h1
    rw [← norm_regionalMatrixReindex e (v-entropyKrausChannel Γ v), map_sub, rChannelReindex] at h1
    change ‖E v-entropyKrausChannel G (E v)‖ ≤ ε at h1
    rw [hv] at h1
    exact h1
  obtain ⟨B,hB⟩ := regionalKraus_exists_interior_column G hG ε hh
  use B
  rw [← norm_reindexedKrausColumn e]
  simpa only [map_sub, StarAlgEquiv.apply_symm_apply] using hB

end TFIMCKG
