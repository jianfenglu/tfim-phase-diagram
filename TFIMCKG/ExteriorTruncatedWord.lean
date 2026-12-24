module
public import TFIMCKG.ExteriorTruncatedGradient
public import TFIMCKG.ExteriorWordEnergy
public import TFIMCKG.ExteriorContourSignal

/-! Actual noncommuting truncated proposal word at right shifted and
real endpoints, with the complete fixed-v Gaussian energy budget. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem exterior_heisenbergTime_one (Q : Matrix n n ℂ) (v : ℝ) :
    heisenbergTime Q 1 v=1 := by
  unfold heisenbergTime
  rw [mul_one,←exterior_exp_smul_add,neg_mul,add_neg_cancel,zero_smul,NormedSpace.exp_zero]

theorem exterior_heisenbergTime_list_prod (Q : Matrix n n ℂ) (v : ℝ)
    (A : List (Matrix n n ℂ)) :
    heisenbergTime Q A.prod v=(A.map (fun X=>heisenbergTime Q X v)).prod := by
  induction A with
  | nil => simpa using exterior_heisenbergTime_one Q v
  | cons x A ih => simp only [List.prod_cons,List.map_cons,heisenbergTime_mul,ih]

def exteriorImaginaryHalf (Q A : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp ((1/2:ℂ) • Q)*A*NormedSpace.exp ((-1/2:ℂ) • Q)

theorem exterior_imaginary_half_mul (Q A B : Matrix n n ℂ) :
    exteriorImaginaryHalf Q (A*B) = exteriorImaginaryHalf Q A*exteriorImaginaryHalf Q B := by
  let U := NormedSpace.exp ((1/2:ℂ) • Q)
  let V := NormedSpace.exp ((-1/2:ℂ) • Q)
  have hi : V*U=1 := by
    dsimp [U,V]
    rw [←exterior_exp_smul_add,show (-1/2:ℂ)+1/2=0 by ring,zero_smul,NormedSpace.exp_zero]
  change U*(A*B)*V=U*A*V*(U*B*V)
  rw [show U*A*V*(U*B*V)=U*A*(V*U)*B*V by noncomm_ring,hi,mul_one]
  noncomm_ring

theorem exterior_imaginary_half_list_prod (Q : Matrix n n ℂ) (A : List (Matrix n n ℂ)) :
    exteriorImaginaryHalf Q A.prod=(A.map (exteriorImaginaryHalf Q)).prod := by
  induction A with
  | nil =>
    simp only [List.prod_nil,List.map_nil,exteriorImaginaryHalf,mul_one]
    rw [←exterior_exp_smul_add,show (1/2:ℂ)+(-1/2)=0 by ring,zero_smul,NormedSpace.exp_zero]
  | cons x A ih => simp only [List.prod_cons,List.map_cons,exterior_imaginary_half_mul,ih]

theorem exteriorTruncatedWord_gradient_bound {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    {m : ℕ} (S : Fin m→Matrix n n ℂ) (Y : Matrix n n ℂ) (v : ℝ) {W c : ℝ} (hW : 0≤W)
    (hc : 1≤c)
    (hn : ∀ j,‖exteriorTruncatedProposal Q (S j) W‖≤c ∧
      ‖exteriorImaginaryHalf Q (exteriorTruncatedProposal Q (S j) W)‖≤c) :
    cutHSNorm (exteriorProposalGradientMap Q Y v ((List.ofFn fun j => exteriorTruncatedProposal Q (S j) W).prod))^2≤
      c^(2*m)*(m:ℝ)*(|(2*Real.pi*gaussianNormalization)⁻¹| *(Real.sqrt (2*W)*Real.exp ((W+1)^2/4)))^2*
        (∑j,∫ z,gaussianParentGradientDensity Q (S j) Y v z) := by
  let P (j : Fin m) := exteriorTruncatedProposal Q (S j) W
  let X := List.ofFn P
  let A (j : Fin m) := heisenbergTime Q (P j) v
  let B (j : Fin m) := heisenbergTime Q (exteriorImaginaryHalf Q (P j)) v
  let C := |(2*Real.pi*gaussianNormalization)⁻¹| *(Real.sqrt (2*W)*Real.exp ((W+1)^2/4))
  let E (j : Fin m) := ∫ z,gaussianParentGradientDensity Q (S j) Y v z
  have hA : heisenbergTime Q X.prod v=(List.ofFn A).prod := by
    rw [exterior_heisenbergTime_list_prod]
    simp [X,List.map_ofFn,A,Function.comp_def]
  have hB : heisenbergTime Q (exteriorImaginaryHalf Q X.prod) v=(List.ofFn B).prod := by
    rw [exterior_imaginary_half_list_prod,exterior_heisenbergTime_list_prod,List.map_map]
    simp [X,List.map_ofFn,B,Function.comp_def]
  have hn₀ (j : Fin m) : ‖A j‖≤c ∧ ‖B j‖≤c := by
    dsimp only [A,B]
    rw [norm_heisenbergTime_spectral _ _ hQ,norm_heisenbergTime_spectral _ _ hQ]
    exact hn j
  have hE (j : Fin m) : 0≤E j :=
    integral_nonneg fun z=>mul_nonneg (gaussianWeight_pos z).le (gaussianHSNormSq_nonneg _)
  have hb (j : Fin m) : cutHSNorm (A j*Y-Y*B j)≤C*Real.sqrt (E j) := by
    have h := exteriorTruncated_gradient_bound hQ (S j) Y v hW
    rw [exteriorProposalGradientMap_apply] at h
    change cutHSNorm (A j*Y-Y*B j)≤_
    exact h
  rw [exteriorProposalGradientMap_apply]
  change cutHSNorm (heisenbergTime Q X.prod v*Y-Y*heisenbergTime Q (exteriorImaginaryHalf Q X.prod) v)^2≤_
  rw [hA,hB]
  exact exterior_word_squared_gradient A B Y hc (by positivity : 0≤C) hn₀ E hE hb

end TFIMCKG
