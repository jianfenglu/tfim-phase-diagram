module
public import TFIMCKG.RegionalModularFilter

/-! Exact intertwining of the entropy modular filter with the Gibbs
fourth-root dressing, including the scalar from the partition function. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem fdDiss (R : (Matrix n n ℂ)ˣ) (X Y : Matrix n n ℂ) :
    entropyKrausConjugate R (X*Y)=entropyKrausConjugate R X*entropyKrausConjugate R Y := by
  let a : Matrix n n ℂ := R
  let b : Matrix n n ℂ := ↑R⁻¹
  have h : b*a=1 := R.inv_val
  change a*(X*Y)*b=(a*X*b)*(a*Y*b)
  simp only [mul_assoc,← mul_assoc b a,h,one_mul]

private theorem fdAdd (R : (Matrix n n ℂ)ˣ) (X Y : Matrix n n ℂ) :
    entropyKrausConjugate R (X+Y)=entropyKrausConjugate R X+entropyKrausConjugate R Y := by
  simp only [entropyKrausConjugate,Matrix.mul_add,Matrix.add_mul]

private theorem fdSub (R : (Matrix n n ℂ)ˣ) (X Y : Matrix n n ℂ) :
    entropyKrausConjugate R (X-Y)=entropyKrausConjugate R X-entropyKrausConjugate R Y := by
  simp only [entropyKrausConjugate,Matrix.mul_sub,Matrix.sub_mul]

private theorem fdSmul (R : (Matrix n n ℂ)ˣ) (z : ℂ) (X : Matrix n n ℂ) :
    entropyKrausConjugate R (z • X)=z • entropyKrausConjugate R X := by
  simp only [entropyKrausConjugate,Matrix.mul_smul,Matrix.smul_mul]

private theorem fdFix (R : (Matrix n n ℂ)ˣ) (X : Matrix n n ℂ)
    (hx : Commute X (R : Matrix n n ℂ)) : entropyKrausConjugate R X=X := by
  change (R : Matrix n n ℂ)*X*(↑R⁻¹ : Matrix n n ℂ)=X
  rw [← hx.eq,mul_assoc,show (R : Matrix n n ℂ)*(↑R⁻¹ : Matrix n n ℂ)=1 from R.val_inv,mul_one]

theorem gibbsFourthUnit_commute_Q [Nonempty n] {Q : Matrix n n ℂ} (H : Q.IsHermitian) :
    Commute Q (entropyGibbsFourthUnit Q H : Matrix n n ℂ) := by
  rw [entropyGibbsFourthUnit_val,gibbsFourthRoot,gibbsWeight]
  exact ((((Commute.refl Q).smul_right (1/4:ℝ)).neg_right).exp_right).smul_right _

/-- The fourth-root conjugation commutes with the *literal* modular filter
of Lemma 7.3, not merely an artificial conjugation by a fixed unitary. -/
theorem entropyModularFilter_dressing [Nonempty n] {Q : Matrix n n ℂ} (H : Q.IsHermitian)
    (B : Matrix n n ℂ) (t : ℝ) :
    let R := entropyGibbsFourthUnit Q H
    entropyKrausConjugate R (entropyModularFilter H B t)=entropyModularFilter H (entropyKrausConjugate R B) t := by
  intro R
  have hR : Commute Q (R : Matrix n n ℂ) := gibbsFourthUnit_commute_Q H
  have hT (s : ℝ) (X : Matrix n n ℂ) : entropyKrausConjugate R (heisenbergTime Q X s)=
      heisenbergTime Q (entropyKrausConjugate R X) s := by
    simp only [heisenbergTime,fdDiss]
    rw [fdFix R _ ((hR.smul_left _).exp_left),fdFix R _ ((hR.smul_left _).exp_left)]
  have h₁ (X : Matrix n n ℂ) : entropyKrausConjugate R (entropyColumnAd Q X)=
      entropyColumnAd Q (entropyKrausConjugate R X) := by
    simp only [entropyColumnAd,fdSub,fdDiss,fdFix R Q hR]
  simp only [entropyModularFilter_eq,hT,entropyBareFilter,fdAdd,fdSmul,h₁]

theorem entropyModularFilter_adjoint [Nonempty n] {Q : Matrix n n ℂ} (H : Q.IsHermitian)
    (B : Matrix n n ℂ) (t : ℝ) : (entropyModularFilter H B t)ᴴ = entropyModularFilter H Bᴴ t := by
  have h (U : Matrix n n ℂ) : (entropyColumnAd Q U)ᴴ=-(entropyColumnAd Q Uᴴ) := by
    simp only [entropyColumnAd,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,H.eq]; abel
  have hneg (U : Matrix n n ℂ) : entropyColumnAd Q (-U)= -entropyColumnAd Q U := by
    simp only [entropyColumnAd,Matrix.mul_neg, Matrix.neg_mul]; abel
  have hreal : star (1/4:ℂ)=1/4 := by change (starRingEnd ℂ) (1/4)=1/4; simp only [map_div₀,map_one,map_ofNat]
  simp only [entropyModularFilter_eq,heisenbergTime_conjTranspose H,entropyBareFilter,Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul,hreal,h,hneg,neg_neg]

end TFIMCKG
