module
public import TFIMCKG.CriticalDissipativeMatrixContraction
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all TFIMCKG.RegionalSemigroupCP

/-! The same contraction for a Bochner integral of genuine jumps:
weighted clock/frequency integration is encoded in the positive measure. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter NormedSpace
set_option backward.isDefEq.respectTransparency false
open scoped Classical Topology BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I n : Type*} [MeasurableSpace I] [Fintype n] [DecidableEq n]

def criticalDissipativeMatrixConj (K : Matrix n n ℂ) : CriticalMatrixEnd n :=
  (LinearMap.mulLeftRight ℂ (Kᴴ,K)).toContinuousLinearMap

theorem criticalDissipativeMatrixConj_apply (K A : Matrix n n ℂ) :
    criticalDissipativeMatrixConj K A=Kᴴ*A*K := rfl

def criticalDissipativeMatrixJump (J : Matrix n n ℂ) : CriticalMatrixEnd n :=
  (2:ℂ)•criticalDissipativeMatrixConj J-
    (LinearMap.mulLeftRight ℂ (Jᴴ*J,1)).toContinuousLinearMap-
    (LinearMap.mulLeftRight ℂ (1,Jᴴ*J)).toContinuousLinearMap

theorem criticalDissipativeMatrixJump_apply (J A : Matrix n n ℂ) :
    criticalDissipativeMatrixJump J A=(2:ℂ)•(Jᴴ*A*J)-(Jᴴ*J)*A-A*(Jᴴ*J) := by
  change (2:ℂ)•(Jᴴ*A*J)-((Jᴴ*J)*A)*1-(1*A)*(Jᴴ*J)=_
  rw [mul_one,one_mul]

def criticalDissipativeChoiCLM : CriticalMatrixEnd n →L[ℂ] Matrix (n×n) (n×n) ℂ :=
  ({toFun := fun T=>entropyChoi T.toLinearMap
    map_add' := by intro L G; ext ⟨i,a⟩ ⟨j,b⟩; rfl
    map_smul' := by intro u L; ext ⟨i,a⟩ ⟨j,b⟩; rfl} :
      CriticalMatrixEnd n→ₗ[ℂ]Matrix (n×n) (n×n) ℂ).toContinuousLinearMap

private theorem critical_conjTranspose_integral
    {m : Type*} [Fintype m] [DecidableEq m]
    (μ : Measure I) (F : I→Matrix m m ℂ) (hF : Integrable F μ) :
    (∫ i,F i ∂μ)ᴴ=∫ i,(F i)ᴴ ∂μ := by
  let T : Matrix m m ℂ→L[ℝ] Matrix m m ℂ :=
    ({ toFun := Matrix.conjTranspose
       map_add' := by intro A B; exact Matrix.conjTranspose_add A B
       map_smul' := by intro a A; simp [Matrix.conjTranspose_smul] } :
        Matrix m m ℂ→ₗ[ℝ]Matrix m m ℂ).toContinuousLinearMap
  exact (T.integral_comp_comm hF).symm

private theorem critical_dissipative_integral_psd
    {m : Type*} [Fintype m] [DecidableEq m]
    (μ : Measure I) (F : I→Matrix m m ℂ) (hF : Integrable F μ)
    (hp : ∀ᵐ i ∂μ,(F i).PosSemidef) : (∫ i,F i ∂μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v=>?_ )
  · unfold Matrix.IsHermitian
    rw [critical_conjTranspose_integral μ F hF]
    exact integral_congr_ae (hp.mono fun i hi=>hi.isHermitian.eq)
  · let f : Matrix m m ℂ→ₗ[ℂ]ℂ :=
      {toFun := fun M=>star v ⬝ᵥ (M *ᵥ v)
       map_add' := by simp [Matrix.add_mulVec,dotProduct_add]
       map_smul' := by simp [Matrix.smul_mulVec,dotProduct_smul]}
    change f.toContinuousLinearMap (∫ i,F i ∂μ)≥0
    rw [←f.toContinuousLinearMap.integral_comp_comm hF]
    exact integral_nonneg_of_ae (hp.mono fun i hi=>hi.dotProduct_mulVec_nonneg v)

theorem criticalDissipativeIntegralGain_choi
    (μ : Measure I) (J : I→Matrix n n ℂ)
    (hG : Integrable (fun i=>criticalDissipativeMatrixConj (J i)) μ) :
    (entropyChoi (∫ i,criticalDissipativeMatrixConj (J i) ∂μ).toLinearMap).PosSemidef := by
  change (criticalDissipativeChoiCLM (∫ i,criticalDissipativeMatrixConj (J i) ∂μ)).PosSemidef
  let T : CriticalMatrixEnd n →L[ℝ] Matrix (n×n) (n×n) ℂ :=
    (criticalDissipativeChoiCLM (n:=n)).restrictScalars ℝ
  change (T (∫ i,criticalDissipativeMatrixConj (J i) ∂μ)).PosSemidef
  have ht := ContinuousLinearMap.integral_comp_comm (𝕜:=ℝ) (E:=CriticalMatrixEnd n) T hG
  rw [←ht]
  have hi := ContinuousLinearMap.integrable_comp (H:=CriticalMatrixEnd n) T hG
  apply critical_dissipative_integral_psd μ _ hi
  exact Eventually.of_forall fun i=>regChoi_conj (J i)

theorem criticalDissipativeIntegral_form
    (μ : Measure I) (J : I→Matrix n n ℂ)
    (hJ : Integrable (fun i=>criticalDissipativeMatrixJump (J i)) μ)
    (hG : Integrable (fun i=>criticalDissipativeMatrixConj (J i)) μ)
    (hK : Integrable (fun i=>(J i)ᴴ*J i) μ) :
    let L := ∫ i,criticalDissipativeMatrixJump (J i) ∂μ
    ∃ (G : CriticalMatrixEnd n) (K : Matrix n n ℂ),
      (∀ A,L A=G A+Kᴴ*A+A*K) ∧ (entropyChoi G.toLinearMap).PosSemidef ∧ L 1=0 := by
  let L := ∫ i,criticalDissipativeMatrixJump (J i) ∂μ
  let G₀ := ∫ i,criticalDissipativeMatrixConj (J i) ∂μ
  let G := (2:ℝ)•G₀
  let H := ∫ i,(J i)ᴴ*J i ∂μ
  let K := -H
  have hKherm : Kᴴ=K := by
    dsimp [K,H]
    rw [Matrix.conjTranspose_neg,critical_conjTranspose_integral μ _ hK]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun i=>by simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hL (A : Matrix n n ℂ) : L A=G A+Kᴴ*A+A*K := by
    let e := (ContinuousLinearMap.apply ℂ (Matrix n n ℂ) A).restrictScalars ℝ
    -- Use the right- and left-multiplication continuous-linear maps, not
    -- point evaluations on wavefunction entries.
    let R : Matrix n n ℂ→L[ℝ]Matrix n n ℂ := (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip A
    let P : Matrix n n ℂ→L[ℝ]Matrix n n ℂ := (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)) A
    rw [hKherm,show K = -H from rfl,neg_mul,mul_neg]
    change e L=(2:ℝ)•e G₀+(-R H)+(-P H)
    unfold L G₀ H
    have h1 := ContinuousLinearMap.integral_comp_comm (𝕜:=ℝ) (E:=CriticalMatrixEnd n) e hJ
    have h2 := ContinuousLinearMap.integral_comp_comm (𝕜:=ℝ) (E:=CriticalMatrixEnd n) e hG
    have h3 := R.integral_comp_comm hK
    have h4 := P.integral_comp_comm hK
    rw [←h1,←h2,←h3,←h4]
    let fG (i : I) := (2:ℝ)•e (criticalDissipativeMatrixConj (J i))
    let fR (i : I) := -R ((J i)ᴴ*J i)
    let fP (i : I) := -P ((J i)ᴴ*J i)
    have hg₀ := ContinuousLinearMap.integrable_comp (H:=CriticalMatrixEnd n) e hG
    have hg : Integrable fG μ := hg₀.smul (2:ℝ)
    have hr : Integrable fR μ := (R.integrable_comp hK).neg
    have hp : Integrable fP μ := (P.integrable_comp hK).neg
    have hf : ∫ i,e (criticalDissipativeMatrixJump (J i)) ∂μ =
        ∫ i,fG i+fR i+fP i ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun i=>by
        change criticalDissipativeMatrixJump (J i) A=
          (2:ℝ)•criticalDissipativeMatrixConj (J i) A+(-((J i)ᴴ*J i*A))+(-(A*((J i)ᴴ*J i)))
        simp only [criticalDissipativeMatrixJump_apply,criticalDissipativeMatrixConj_apply,sub_eq_add_neg,
          two_smul ℂ,two_smul ℝ]
    rw [hf]
    change (∫ i,(fG+fR) i+fP i ∂μ)=_
    rw [integral_add (hg.add hr) hp]
    simp only [Pi.add_apply,integral_add hg hr,fG,fR,fP,integral_smul,integral_neg]
  have hGpos : (entropyChoi G.toLinearMap).PosSemidef := by
    have he : entropyChoi G.toLinearMap=(2:ℝ)•entropyChoi G₀.toLinearMap := by
      ext ⟨a,i⟩ ⟨b,j⟩
      rfl
    rw [he]
    exact (criticalDissipativeIntegralGain_choi μ J hG).smul (by norm_num)
  have hU : L 1=0 := by
    let e := (ContinuousLinearMap.apply ℂ (Matrix n n ℂ) (1 : Matrix n n ℂ)).restrictScalars ℝ
    change e (∫ i,criticalDissipativeMatrixJump (J i) ∂μ)=0
    have he := ContinuousLinearMap.integral_comp_comm (𝕜:=ℝ) (E:=CriticalMatrixEnd n) e hJ
    rw [←he,←integral_zero]
    apply integral_congr_ae
    exact Eventually.of_forall fun i=>by
      change criticalDissipativeMatrixJump (J i) 1=0
      simp only [criticalDissipativeMatrixJump_apply,one_mul,mul_one,two_smul ℂ]
      abel
  exact ⟨G,K,hL,hGpos,hU⟩

theorem criticalDissipativeIntegralExp_norm_le_one [Nonempty n]
    (μ : Measure I) (J : I→Matrix n n ℂ)
    (hJ : Integrable (fun i=>criticalDissipativeMatrixJump (J i)) μ)
    (hG : Integrable (fun i=>criticalDissipativeMatrixConj (J i)) μ)
    (hK : Integrable (fun i=>(J i)ᴴ*J i) μ)
    (t : ℝ) (ht : 0≤t) :
    ‖exp (t•∫ i,criticalDissipativeMatrixJump (J i) ∂μ)‖≤1 := by
  obtain ⟨G,K,hL,hP,hU⟩ := criticalDissipativeIntegral_form μ J hJ hG hK
  exact criticalDissipativeMatrixExp_norm_le_one _ G K hL hP hU t ht

theorem criticalDissipativeSumIntegralExp_norm_le_one [Nonempty n] {c : Type*}
    (S : Finset c) (μ : c→Measure I) (J : c→I→Matrix n n ℂ)
    (hJ : ∀ x,Integrable (fun i=>criticalDissipativeMatrixJump (J x i)) (μ x))
    (hG : ∀ x,Integrable (fun i=>criticalDissipativeMatrixConj (J x i)) (μ x))
    (hK : ∀ x,Integrable (fun i=>(J x i)ᴴ*J x i) (μ x))
    (t : ℝ) (ht : 0≤t) :
    ‖exp (t•∑ x∈S,∫ i,criticalDissipativeMatrixJump (J x i) ∂μ x)‖≤1 := by
  let L (x : c) := ∫ i,criticalDissipativeMatrixJump (J x i) ∂μ x
  have h (x : c) := criticalDissipativeIntegral_form (μ x) (J x) (hJ x) (hG x) (hK x)
  choose G K hL hPos hU using h
  have hEq (A : Matrix n n ℂ) :
      (∑ x∈S,L x) A=(∑ x∈S,G x) A+(∑ x∈S,K x)ᴴ*A+A*(∑ x∈S,K x) := by
    simp only [sum_apply,Matrix.conjTranspose_sum,
      Matrix.sum_mul,Matrix.mul_sum,L]
    simp_rw [hL,Finset.sum_add_distrib]
  have hGain : (entropyChoi (∑ x∈S,G x).toLinearMap).PosSemidef := by
    have he : entropyChoi (∑ x∈S,G x).toLinearMap=∑ x∈S,entropyChoi (G x).toLinearMap := by
      change criticalDissipativeChoiCLM (∑ x∈S,G x)=∑ x∈S,criticalDissipativeChoiCLM (G x)
      exact map_sum criticalDissipativeChoiCLM G S
    rw [he,←Matrix.nonneg_iff_posSemidef]
    exact Finset.sum_nonneg fun x _=>(hPos x).nonneg
  have hUnit : (∑ x∈S,L x) 1=0 := by
    simp only [sum_apply,L,hU,Finset.sum_const_zero]
  exact criticalDissipativeMatrixExp_norm_le_one _ _ _ hEq hGain hUnit t ht

end TFIMCKG
