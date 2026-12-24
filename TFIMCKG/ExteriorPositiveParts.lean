module
public import TFIMCKG.ExteriorDoubledHeatKraus
public import TFIMCKG.ExteriorHeatCross

/-! Four positive quadrants for a complex Hilbert–Schmidt matrix,
with total energy bounded by the original doubled CKG energy. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

theorem exterior_doubled_generator_star {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian) (X : Matrix n n ℂ) :
    (exteriorDoubledHeatGenerator hQ p X)ᴴ=exteriorDoubledHeatGenerator hQ p Xᴴ := by
  let U := (gibbsFourthRoot_posDef Q hQ).isUnit.unit
  let E := matrixSandwichEquiv U
  let R : Matrix n n ℂ := U
  let W : Matrix n n ℂ := ↑(U⁻¹)
  have hR : R.IsHermitian := by
    dsimp only [R,U]
    rw [IsUnit.unit_spec]
    exact (gibbsFourthRoot_posDef Q hQ).isHermitian
  have hW : W.IsHermitian := exterior_inverse_hermitian U hR
  change (E (gaussianHeisenbergLinearMap hQ p (E.symm X)))ᴴ=
    E (gaussianHeisenbergLinearMap hQ p (E.symm Xᴴ))
  have hR' : (↑U : Matrix n n ℂ)ᴴ=(↑U : Matrix n n ℂ) := hR.eq
  have hW' : (↑(U⁻¹) : Matrix n n ℂ)ᴴ=(↑(U⁻¹) : Matrix n n ℂ) := hW.eq
  simp only [E,matrixSandwichEquiv_apply,exterior_sandwich_inv,gaussianHeisenbergLinearMap_apply hQ p hp,
    Matrix.conjTranspose_mul,gaussianHeisenberg_conjTranspose,hR',hW',mul_assoc]

theorem exterior_trace_mul_hermitian_im_zero {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : ((A*B).trace).im=0 := by
  apply Complex.conj_eq_iff_im.mp
  change star ((A*B).trace)=(A*B).trace
  rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hA.eq,hB.eq,Matrix.trace_mul_comm]

theorem exterior_generator_energy_re_im (G : Matrix n n ℂ→L[ℂ] Matrix n n ℂ)
    (hG : ∀ X : Matrix n n ℂ, X.IsHermitian → (G X).IsHermitian)
    (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    exteriorGeneratorEnergy G (A+Complex.I • B)=exteriorGeneratorEnergy G A+exteriorGeneratorEnergy G B := by
  have hr := exterior_trace_mul_hermitian_im_zero hA (hG B hB)
  have hi := exterior_trace_mul_hermitian_im_zero hB (hG A hA)
  unfold exteriorGeneratorEnergy
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hA.eq,hB.eq,map_add,map_smul,neg_add_rev,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,Matrix.mul_neg,Matrix.trace_neg,Complex.neg_re,
    Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.star_def,
    Complex.conj_I,Complex.neg_im,Complex.neg_re,hi]
  ring_nf
  simp only [Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,hr]
  ring

theorem exterior_generator_hs_re_im (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    cutHSNorm (A+Complex.I • B)^2=cutHSNorm A^2+cutHSNorm B^2 := by
  have h := exterior_generator_energy_re_im (-(1:Matrix n n ℂ→L[ℂ] Matrix n n ℂ))
    (fun X hX=>by simpa using hX.neg) A B hA hB
  have hh (X : Matrix n n ℂ) :
      exteriorGeneratorEnergy (-(1:Matrix n n ℂ→L[ℂ] Matrix n n ℂ)) X=cutHSNorm X^2 := by
    rw [cutHSNorm_sq,←Complex.ofReal_re (gaussianHSNormSq X),←trace_conjTranspose_mul_eq_gaussianHSNormSq]
    simp [exteriorGeneratorEnergy]
  simpa only [hh] using h

theorem exterior_generator_hs_positive_parts (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    cutHSNorm A⁺ ^2+cutHSNorm A⁻ ^2=cutHSNorm A^2 := by
  let P := A⁺
  let N := A⁻
  have hP : P.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A)).isHermitian
  have hN : N.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg A)).isHermitian
  have hPN : P*N=0 := CFC.posPart_mul_negPart A
  have hNP : N*P=0 := CFC.negPart_mul_posPart A
  have hsub : P-N=A := CFC.posPart_sub_negPart A hA
  have hs : (P-N)ᴴ*(P-N)=Pᴴ*P+Nᴴ*N := by
    simp only [Matrix.conjTranspose_sub,hP.eq,hN.eq,sub_mul,mul_sub,hPN,hNP,sub_zero,zero_sub,sub_neg_eq_add]
  have hm := congrArg (fun M : Matrix n n ℂ=>M.trace.re) hs
  rw [hsub] at hm
  symm
  simp only [cutHSNorm_sq]
  simpa only [Matrix.trace_add,Complex.add_re,trace_conjTranspose_mul_eq_gaussianHSNormSq,Complex.ofReal_re] using hm

theorem exterior_doubled_four_positive_parts {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian) (Y : Matrix n n ℂ) :
    ∃ A B C D : Matrix n n ℂ, A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧ D.PosSemidef ∧
      Y=(A-B)+Complex.I • (C-D) ∧
      cutHSNorm A^2+cutHSNorm B^2+cutHSNorm C^2+cutHSNorm D^2=cutHSNorm Y^2 ∧
      gaussianParentForm Q p A+gaussianParentForm Q p B+gaussianParentForm Q p C+gaussianParentForm Q p D≤
        gaussianParentForm Q p Y := by
  let G := exteriorDoubledHeatGenerator hQ p
  let R : Matrix n n ℂ := (1/2:ℂ) • (Y+Yᴴ)
  let I : Matrix n n ℂ := (-Complex.I/2) • (Y-Yᴴ)
  have hR : R.IsHermitian := by
    change Rᴴ=R
    unfold R
    simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose]
    have h : star (1/2:ℂ)=1/2 := by simp
    rw [h,add_comm]
  have hI : I.IsHermitian := by
    change Iᴴ=I
    unfold I
    simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose]
    have h : star (-Complex.I/2:ℂ)=Complex.I/2 := by simp
    rw [h,←neg_sub,smul_neg,←neg_smul,neg_div]
  have he : R+Complex.I • I=Y := by
    unfold R I
    simp only [smul_smul,smul_add,smul_sub]
    have h : Complex.I*(-Complex.I/2)=(1/2:ℂ) := by
      linear_combination (-1/2:ℂ)*Complex.I_mul_I
    rw [h]
    module
  have hG (X : Matrix n n ℂ) (hX : X.IsHermitian) : (G X).IsHermitian := by
    change (exteriorDoubledHeatGenerator hQ p X)ᴴ=_
    rw [exterior_doubled_generator_star hQ p hp,hX.eq]
  have hpR := (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg R))
  have hnR := (Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg R))
  have hpI := (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg I))
  have hnI := (Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg I))
  refine ⟨R⁺,R⁻,I⁺,I⁻,hpR,hnR,hpI,hnI,?_,?_,?_⟩
  · rw [CFC.posPart_sub_negPart R hR,CFC.posPart_sub_negPart I hI,he]
  · have h := exterior_generator_hs_re_im R I hR hI
    rw [he,←exterior_generator_hs_positive_parts R hR,←exterior_generator_hs_positive_parts I hI] at h
    linarith only [h]
  · have H1 := exterior_heat_positive_parts_energy G (exterior_doubled_heat_positive hQ p hp)
      R⁺ R⁻ hpR hnR (CFC.posPart_mul_negPart R)
    have H2 := exterior_heat_positive_parts_energy G (exterior_doubled_heat_positive hQ p hp)
      I⁺ I⁻ hpI hnI (CFC.posPart_mul_negPart I)
    rw [CFC.posPart_sub_negPart R hR] at H1
    rw [CFC.posPart_sub_negPart I hI] at H2
    have h := exterior_generator_energy_re_im G hG R I hR hI
    rw [he] at h
    have e (Z : Matrix n n ℂ) : exteriorGeneratorEnergy G Z=gaussianParentForm Q p Z :=
      (gaussianParentForm_eq_neg_doubledGenerator hQ p hp Z).symm
    simp only [←e]
    linarith only [h,H1,H2]

end TFIMCKG
