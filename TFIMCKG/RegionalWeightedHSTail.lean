module
public import TFIMCKG.RegionalDressedColumns
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Whole Hilbert--Schmidt superoperator-column error from a physical
Kraus-column approximation, with no Kraus-count or volume fee. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix Matrix.Norms.L2Operator CStarAlgebra MatrixOrder ComplexOrder Kronecker
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

omit [DecidableEq n] in
private theorem hsq_pos (Y : Matrix n n ℂ) : 0 ≤ entropyTransportHSquared Y :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg).1

omit [DecidableEq n] in
private theorem hsq_adj (Y : Matrix n n ℂ) : entropyTransportHSquared Yᴴ = entropyTransportHSquared Y := by
  simp only [entropyTransportHSquared,Matrix.conjTranspose_conjTranspose]
  rw [Matrix.trace_mul_comm]

omit [DecidableEq n] in
private theorem hsq_sub (A B : Matrix n n ℂ) :
    entropyTransportHSquared (A-B) ≤ 2*entropyTransportHSquared A + 2*entropyTransportHSquared B := by
  have h : entropyTransportHSquared (A-B) + entropyTransportHSquared (A+B) =
      2*entropyTransportHSquared A + 2*entropyTransportHSquared B := by
    simp only [entropyTransportHSquared, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.trace_sub,
      Matrix.trace_add, Complex.add_re, Complex.sub_re]; ring
  linarith [hsq_pos (A+B)]

/-- Left multiplication by a physical operator column on arbitrary HS inputs
is bounded by the same collective spectral column norm. -/
theorem regionalHS_left_column (A : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) :
    (∑ a, entropyTransportHSquared (A a*Y)) ≤ ‖regionalKrausColumn A‖^2*entropyTransportHSquared Y := by
  let C := regionalKrausColumn A
  let G := Cᴴ*C
  have hg : G = ∑ a, (A a)ᴴ*A a := by
    ext i j; simp [G,C,regionalKrausColumn, Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply]
  have hG : IsSelfAdjoint G := (Matrix.posSemidef_conjTranspose_mul_self C).isHermitian
  have hp : (algebraMap ℝ (Matrix n n ℂ) ‖G‖ - G).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hG.le_algebraMap_norm_self)
  have tr := (Complex.nonneg_iff.mp (hp.conjTranspose_mul_mul_same Y).trace_nonneg).1
  have he : (∑ a, entropyTransportHSquared (A a*Y)) = (Yᴴ*G*Y).trace.re := by
    simp only [entropyTransportHSquared, Matrix.conjTranspose_mul, ← Complex.re_sum,← Matrix.trace_sum,hg]
    have ha (a : ι) : (Yᴴ*(A a)ᴴ)*(A a*Y)=Yᴴ*((A a)ᴴ*A a)*Y := by simp only [mul_assoc]
    simp only [ha, ← Finset.sum_mul,← Finset.mul_sum]
  rw [he]
  have hnorm : ‖G‖ = ‖regionalKrausColumn A‖^2 := by
    dsimp only [G,C]; rw [Matrix.l2_opNorm_conjTranspose_mul_self,pow_two]
  rw [← hnorm]
  simp only [Algebra.algebraMap_eq_smul_one,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,mul_one,
    smul_mul_assoc,Matrix.trace_sub,Matrix.trace_smul,Complex.sub_re,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at tr
  exact sub_nonneg.mp tr

/-- H-column's right coefficients are adjoints. Both left and right
multiplications satisfy the column bound; no factor is lost to the number
of matrices. -/
theorem regionalHS_commutator_column (A : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) :
    (∑ a, entropyTransportHSquared (A a*Y-Y*(A a)ᴴ)) ≤
      4*‖regionalKrausColumn A‖^2*entropyTransportHSquared Y := by
  have hl := regionalHS_left_column A Y
  have hr : (∑ a, entropyTransportHSquared (Y*(A a)ᴴ)) ≤ ‖regionalKrausColumn A‖^2*entropyTransportHSquared Y := by
    have hh (a : ι) : entropyTransportHSquared (Y*(A a)ᴴ) = entropyTransportHSquared (A a * Yᴴ) := by
      rw [← hsq_adj (Y*(A a)ᴴ),Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simpa only [hh,hsq_adj] using regionalHS_left_column A Yᴴ
  calc
    _ ≤ ∑ a, (2*entropyTransportHSquared (A a*Y)+2*entropyTransportHSquared (Y*(A a)ᴴ)) :=
      Finset.sum_le_sum fun a _ => hsq_sub _ _
    _ ≤ _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]; linarith

private theorem hsInvHermitian (R : (Matrix n n ℂ)ˣ)
    (hR : ((R : Matrix n n ℂ)).IsHermitian) :
    (↑R⁻¹ : Matrix n n ℂ).IsHermitian := by
  let r : Matrix n n ℂ := R
  let s : Matrix n n ℂ := ↑R⁻¹
  have hrs : r * s = 1 := R.val_inv
  have hsr : s * r = 1 := R.inv_val
  have hh := congrArg Matrix.conjTranspose hsr
  change (s * r)ᴴ = (1 : Matrix n n ℂ)ᴴ at hh
  rw [Matrix.conjTranspose_mul, hR.eq, Matrix.conjTranspose_one] at hh
  change sᴴ = s
  calc
    sᴴ = s * (r * sᴴ) := by rw [← mul_assoc, hsr, one_mul]
    _ = s := by rw [hh, mul_one]

private theorem weightedAction_matrix (R : (Matrix n n ℂ)ˣ) (hR : (R : Matrix n n ℂ).IsHermitian)
    (H Y : Matrix n n ℂ) (hH : H.IsHermitian) :
    entropyWeightedComm R H Y = (entropyKrausConjugate R H)*Y - Y*(entropyKrausConjugate R H)ᴴ := by
  unfold entropyWeightedComm entropyKrausConjugate
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR.eq, (hsInvHermitian R hR).eq,
    hH.eq, mul_assoc (↑R⁻¹ : Matrix n n ℂ)]

/-- The H half of Lemma 7.2, before re-expression of the exponential tail as
moments: strictly interior approximating weighted-commutator superoperators
simultaneously approximate the *entire* Hermitian Kraus column on every HS
input, with squared error at most 8 times the exterior fixing error. -/
theorem tfimRegional_weightedH_HS_locality (K g : ℝ) :
    ∃ θ C : ℝ, 0<θ ∧ θ≤1 ∧ 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (B S : Finset (Site L))
      (r : ℕ), 0<r → (∀ x ∈ B, spinLightConeBall b x r ⊆ S) → ∀ (t : ℝ) (ht : 0≤t),
    let Φ := tfimRegionalSemigroupCP L b K g B t ht
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
    let E := regionalMatrixReindex (spinRegisterSplit S)
    let ε := t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))
    ∃ A : (SpinConfig (Site L) × SpinConfig (Site L)) × Bool → SpinCutMatrix S,
    ∀ Y : SpinCutMatrix (Site L),
      ∑ j, entropyTransportHSquared (entropyWeightedComm R (entropyHermitianKrausList R Γ j) Y -
        (let P := E.symm (A j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))); P*Y-Y*Pᴴ)) ≤
        8*ε*entropyTransportHSquared Y := by
  obtain ⟨θ,C,hθ,hle,hC,H⟩ := tfimRegional_localized_dressed_column K g
  refine ⟨θ,C,hθ,hle,hC,?_⟩
  intro L b B S r hr hs t ht
  obtain ⟨A,hA⟩ := H L b B S r hr hs t ht
  refine ⟨A,?_⟩
  intro Y
  let Q := hamiltonian L b K g
  let hQ := hamiltonian_isHermitian L b K g
  let R := entropyGibbsFourthUnit Q hQ
  let G := entropyCanonicalKraus (tfimRegionalSemigroupCP L b K g B t ht).toLinearMap
  let E := regionalMatrixReindex (spinRegisterSplit S)
  let ε := t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))
  let P j := E.symm (A j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))
  let D j := entropyKrausConjugate R (entropyHermitianKrausList R G j) - P j
  have hE : 0 ≤ ε := by dsimp [ε]; positivity
  have hc : ‖regionalKrausColumn D‖ ≤ Real.sqrt (2*ε) := hA
  have hR : ((R : SpinCutMatrix (Site L))).IsHermitian := by
    rw [show (R:SpinCutMatrix (Site L)) = gibbsFourthRoot Q hQ from entropyGibbsFourthUnit_val Q hQ]
    exact (gibbsFourthRoot_posDef Q hQ).isHermitian
  have he j : entropyWeightedComm R (entropyHermitianKrausList R G j) Y -
        (P j*Y-Y*(P j)ᴴ) = D j*Y-Y*(D j)ᴴ := by
    rw [weightedAction_matrix R hR _ _ (entropyHermitianKrausList_isHermitian R G j)]
    simp only [D,Matrix.sub_mul,Matrix.mul_sub,Matrix.conjTranspose_sub]
    abel
  have hu : ‖regionalKrausColumn D‖^2 ≤ 2*ε := by
    calc
      _ ≤ (Real.sqrt (2*ε))^2 := pow_le_pow_left₀ (norm_nonneg _) hc _
      _ = _ := Real.sq_sqrt (by positivity)
  change (∑ j, entropyTransportHSquared (entropyWeightedComm R (entropyHermitianKrausList R G j) Y -
        (P j*Y-Y*(P j)ᴴ))) ≤ _
  simp_rw [he]
  apply (regionalHS_commutator_column D Y).trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (hsq_pos Y)).trans_eq (by dsimp only [ε]; ring)

end TFIMCKG
