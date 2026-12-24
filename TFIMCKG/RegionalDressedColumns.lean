module
public import TFIMCKG.TFIMRegionalColumns

/-! Locality of the left-dressed Hermitian coefficient column of Appendix A. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators Matrix.Norms.L2Operator Kronecker CStarAlgebra MatrixOrder ComplexOrder
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

def localizedKrausPair (A D : Matrix n n ℂ) (k : Bool) : Matrix n n ℂ :=
  if k then entropyKrausPlus A D else entropyKrausMinus A D

private theorem regional_pair_gram (A B : Matrix n n ℂ) :
    (entropyKrausPlus A B)ᴴ * entropyKrausPlus A B +
      (entropyKrausMinus A B)ᴴ * entropyKrausMinus A B =
      (1 / 2 : ℂ) • (Aᴴ * A + Bᴴ * B) := by
  have h₁ : star (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by
    change (starRingEnd ℂ) (1 / 2) * (1 / 2) = 1 / 4
    rw [map_div₀, map_one, map_ofNat]
    norm_num
  have h₂ : star (-Complex.I / 2 : ℂ) * (-Complex.I / 2) = 1 / 4 := by
    change (starRingEnd ℂ) (-Complex.I / 2) * (-Complex.I / 2) = 1 / 4
    simp only [map_div₀, map_neg, Complex.conj_I, neg_neg, map_ofNat]
    calc
      _ = - (Complex.I * Complex.I) / 4 := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_neg]
  unfold entropyKrausPlus entropyKrausMinus
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    smul_mul_smul_comm]
  rw [h₁, h₂, ← smul_add]
  have h : (Aᴴ + Bᴴ) * (A + B) + (Aᴴ - Bᴴ) * (A - B) =
      (Aᴴ * A + Bᴴ * B) + (Aᴴ * A + Bᴴ * B) := by noncomm_ring
  rw [h, smul_add, ← add_smul]
  congr 1
  norm_num

omit [DecidableEq n] in
private theorem dressed_col_gram (A : ι → Matrix n n ℂ) :
    (regionalKrausColumn A)ᴴ * regionalKrausColumn A = ∑ a, (A a)ᴴ * A a := by
  ext i j
  simp [regionalKrausColumn, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply]

private theorem dPair_column {A D : ι → Matrix n n ℂ} {δ : ℝ}
    (hA : ‖regionalKrausColumn A‖ ≤ δ) (hD : ‖regionalKrausColumn D‖ ≤ δ) :
    ‖regionalKrausColumn (fun j : ι × Bool => localizedKrausPair (A j.1) (D j.1) j.2)‖ ≤ δ := by
  let P (j : ι × Bool) := localizedKrausPair (A j.1) (D j.1) j.2
  let C (F : ι → Matrix n n ℂ) := (regionalKrausColumn F)ᴴ * regionalKrausColumn F
  have h (F : ι → Matrix n n ℂ) : ‖C F‖ = ‖regionalKrausColumn F‖^2 := by
    dsimp only [C]
    rw [Matrix.l2_opNorm_conjTranspose_mul_self,pow_two]
  have he : (regionalKrausColumn P)ᴴ * regionalKrausColumn P = (1/2:ℂ) • (C A+C D) := by
    simp only [dressed_col_gram,C,Fintype.sum_prod_type,Fintype.sum_bool,P,localizedKrausPair,
      ite_true,Bool.false_eq_true,ite_false,regional_pair_gram,← Finset.smul_sum,Finset.sum_add_distrib]
  have hs : ‖regionalKrausColumn P‖^2 ≤ (‖regionalKrausColumn A‖^2+‖regionalKrausColumn D‖^2)/2 := by
    rw [pow_two,← Matrix.l2_opNorm_conjTranspose_mul_self,he,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans_eq
    rw [h,h]; ring
  nlinarith [norm_nonneg (regionalKrausColumn P), norm_nonneg (regionalKrausColumn A),
    norm_nonneg (regionalKrausColumn D),sq_le_sq' (by linarith [norm_nonneg (regionalKrausColumn A)]) hA,
    sq_le_sq' (by linarith [norm_nonneg (regionalKrausColumn D)]) hD]

omit [Fintype n] [DecidableEq n] in
private theorem dPair_sub (A B C D : Matrix n n ℂ) (k : Bool) :
    localizedKrausPair A B k - localizedKrausPair C D k = localizedKrausPair (A-C) (B-D) k := by
  cases k <;> simp only [localizedKrausPair,ite_true,Bool.false_eq_true,ite_false,
    entropyKrausPlus,entropyKrausMinus,smul_add,smul_sub] <;> abel

omit [Fintype ι] in
private theorem dConjugate_pair (R : (Matrix n n ℂ)ˣ) (hR : ((R : Matrix n n ℂ)).IsHermitian)
    (Γ : ι → Matrix n n ℂ) (j : ι × Bool) :
    entropyKrausConjugate R (entropyHermitianKrausList R Γ j) =
      localizedKrausPair (entropyKrausDual (R*R) (Γ j.1)) (Γ j.1) j.2 := by
  rcases j with ⟨a,k⟩
  cases k
  · exact entropyKrausConjugate_minus_dressed R hR _
  · exact entropyKrausConjugate_plus_dressed R hR _

/-- Applying the fourth-root Gibbs dressing to the Hermitian HS list converts
it to the real/imaginary combinations of the two localized physical Kraus
lists without paying a condition number. This controls the *whole* H column. -/
theorem tfimRegional_localized_dressed_column (K g : ℝ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ C ∧ ∀ (L : ℕ) (b : Boundary) (B S : Finset (Site L))
      (r : ℕ), 0 < r → (∀ x ∈ B, spinLightConeBall b x r ⊆ S) → ∀ (t : ℝ) (ht : 0 ≤ t),
    let Φ := tfimRegionalSemigroupCP L b K g B t ht
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
    let E := regionalMatrixReindex (spinRegisterSplit S)
    let ε := t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))
    ∃ A : (SpinConfig (Site L) × SpinConfig (Site L)) × Bool → SpinCutMatrix S,
      ‖regionalKrausColumn (fun j => entropyKrausConjugate R (entropyHermitianKrausList R Γ j) -
         E.symm (A j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))))‖ ≤ Real.sqrt (2*ε) := by
  obtain ⟨θ,C,hθ,hle,hC,H⟩ := tfimRegional_localized_dual_columns K g
  refine ⟨θ,C,hθ,hle,hC,?_⟩
  intro L b B S r hr hs t ht
  obtain ⟨A,D,hA,hD⟩ := H L b B S r hr hs t ht
  let Q := hamiltonian L b K g
  let hQ := hamiltonian_isHermitian L b K g
  let R := entropyGibbsFourthUnit Q hQ
  let Ω := (gibbsSqrt_posDef Q hQ).isUnit.unit
  let G := entropyCanonicalKraus (tfimRegionalSemigroupCP L b K g B t ht).toLinearMap
  let E := regionalMatrixReindex (spinRegisterSplit S)
  let inj (P : SpinCutMatrix S) := E.symm (P ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))
  have hΩ : R*R=Ω := by
    apply Units.ext
    calc
      (_ : SpinCutMatrix (Site L)) = gibbsFourthRoot Q hQ * gibbsFourthRoot Q hQ := by
        rw [Units.val_mul]; simp only [R,entropyGibbsFourthUnit_val]
      _ = gibbsSqrt Q hQ := gibbsFourthRoot_mul_self Q hQ
      _ = _ := (IsUnit.unit_spec _).symm
  have hR : ((R : SpinCutMatrix (Site L))).IsHermitian := by
    change ((entropyGibbsFourthUnit Q hQ : _) : SpinCutMatrix (Site L)).IsHermitian
    rw [entropyGibbsFourthUnit_val]; exact (gibbsFourthRoot_posDef Q hQ).isHermitian
  have hfix (P T : SpinCutMatrix S) (k : Bool) :
      inj (localizedKrausPair P T k) = localizedKrausPair (inj P) (inj T) k := by
    have hsub : (P-T) ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)) = P ⊗ₖ 1 - T ⊗ₖ 1 := by
      ext i j; simp [Matrix.kroneckerMap,sub_mul]
    cases k <;> simp only [inj,localizedKrausPair,ite_true, Bool.false_eq_true,ite_false,
      entropyKrausPlus,entropyKrausMinus,Matrix.smul_kronecker, Matrix.add_kronecker,
      hsub,map_add,map_sub,map_smul]
  refine ⟨fun j => localizedKrausPair (D j.1) (A j.1) j.2,?_⟩
  let D' a := entropyKrausDual Ω (G a) - inj (D a)
  let A' a := G a - inj (A a)
  have hh := dPair_column (A := D') (D := A') hD hA
  change ‖regionalKrausColumn (fun j => entropyKrausConjugate R (entropyHermitianKrausList R G j) -
    inj (localizedKrausPair (D j.1) (A j.1) j.2))‖ ≤ _
  simpa only [dConjugate_pair R hR,hΩ,hfix,dPair_sub,D',A'] using hh

end TFIMCKG
