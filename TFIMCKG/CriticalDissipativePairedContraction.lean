module
public import TFIMCKG.CriticalDissipativeMatrixIntegral
public import TFIMCKG.CriticalPauliInfluence

/-! The matrix contraction is literally the doubled-Hilbert contraction:
conjugate the generator along the paired computational-basis star
isomorphism. It acts on the same Pauli-local operator algebra. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter NormedSpace
set_option backward.isDefEq.respectTransparency false
open scoped Classical Topology CStarAlgebra Matrix Matrix.Norms.L2Operator

variable {I s : Type*} [MeasurableSpace I] [Fintype s] [DecidableEq s]

def criticalDissipativePairedCLE (s : Type*) [Fintype s] [DecidableEq s] :
    SpinCutMatrix (s×Bool)≃L[ℂ]CriticalPairedOp s :=
  (exteriorLRPairedMap s).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

def criticalDissipativePairedConjugation (s : Type*) [Fintype s] [DecidableEq s] :
    CriticalMatrixEnd (SpinConfig (s×Bool))→ₐ[ℂ]
      (CriticalPairedOp s→L[ℂ]CriticalPairedOp s) where
  toFun F := (criticalDissipativePairedCLE s).toContinuousLinearMap.comp
    (F.comp (criticalDissipativePairedCLE s).symm.toContinuousLinearMap)
  map_zero' := by ext A : 1; simp
  map_add' F G := by ext A : 1; simp
  map_one' := by ext A : 1; exact (criticalDissipativePairedCLE s).apply_symm_apply A
  map_mul' F G := by
    ext A : 1
    change criticalDissipativePairedCLE s (F (G ((criticalDissipativePairedCLE s).symm A)))=_
    change _=criticalDissipativePairedCLE s (F ((criticalDissipativePairedCLE s).symm
      (criticalDissipativePairedCLE s (G ((criticalDissipativePairedCLE s).symm A)))))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  commutes' c := by
    ext A : 1
    simp only [Algebra.algebraMap_eq_smul_one]
    change criticalDissipativePairedCLE s (c•(criticalDissipativePairedCLE s).symm A)=c•A
    rw [map_smul,ContinuousLinearEquiv.apply_symm_apply]

def criticalDissipativeConjugationCLMAux
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E≃L[ℂ]F) :
    (E→L[ℂ]E)→L[ℂ](F→L[ℂ]F) :=
  (ContinuousLinearMap.compL ℂ F E F e.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℂ F E E).flip e.symm.toContinuousLinearMap)

def criticalDissipativePairedConjugationCLM (s : Type*) [Fintype s] [DecidableEq s] :
    CriticalMatrixEnd (SpinConfig (s×Bool))→L[ℂ]
      (CriticalPairedOp s→L[ℂ]CriticalPairedOp s) :=
  criticalDissipativeConjugationCLMAux (criticalDissipativePairedCLE s)

def criticalDissipativeEndExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : E→L[ℂ]E) : E→L[ℂ]E := exp T

private theorem criticalDissipativeConj_exp_aux
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : (E→L[ℂ]E)→ₐ[ℂ](F→L[ℂ]F)) (C : (E→L[ℂ]E)→L[ℂ](F→L[ℂ]F))
    (hC : ∀ X, C X=A X) (D : E→L[ℂ]E) :
    A (criticalDissipativeEndExp D)=criticalDissipativeEndExp (A D) := by
  unfold criticalDissipativeEndExp
  rw [←hC (exp D),congrFun (exp_eq_tsum (𝕂:=ℂ)) D,
    congrFun (exp_eq_tsum (𝕂:=ℂ)) (A D),C.map_tsum (expSeries_summable' D)]
  apply tsum_congr
  intro k
  change C ((k.factorial:ℂ)⁻¹•D^k)=(k.factorial:ℂ)⁻¹•(A D)^k
  rw [hC,map_smul,map_pow]

private theorem criticalDissipativePairedConj_exp
    (D : CriticalMatrixEnd (SpinConfig (s×Bool))) :
    criticalDissipativePairedConjugation s (exp D)=
      criticalDissipativeEndExp (criticalDissipativePairedConjugation s D) :=
  criticalDissipativeConj_exp_aux
    (criticalDissipativePairedConjugation s) (criticalDissipativePairedConjugationCLM s)
    (fun _=>rfl) D

theorem criticalDissipativePairedConjugation_norm_le
    (F : CriticalMatrixEnd (SpinConfig (s×Bool))) :
    ‖criticalDissipativePairedConjugation s F‖≤‖F‖ := by
  let e := exteriorLRPairedMap s
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro A
  change ‖e (F (e.symm A))‖≤‖F‖*‖A‖
  rw [exterior_lr_pairedMap_norm,
    show ‖A‖=‖e.symm A‖ by
      exact (congrArg norm (e.apply_symm_apply A)).symm.trans (exterior_lr_pairedMap_norm _)]
  exact F.le_opNorm _

theorem criticalDissipativePairedConjugation_jump (J : SpinCutMatrix (s×Bool)) :
    criticalDissipativePairedConjugation s (criticalDissipativeMatrixJump J)=
      criticalAuxDarkJump (exteriorLRPairedMap s J) := by
  let e := exteriorLRPairedMap s
  ext A : 1
  change e (criticalDissipativeMatrixJump J (e.symm A))=_
  rw [criticalDissipativeMatrixJump_apply,criticalAuxDarkJump_apply]
  rw [←Matrix.star_eq_conjTranspose]
  simp only [map_sub,map_smul,map_mul,map_star,e.apply_symm_apply,e]

theorem criticalDissipativePairedIntegralExp_norm_le_one
    (μ : Measure I) (J : I→SpinCutMatrix (s×Bool))
    (hJ : Integrable (fun i=>criticalDissipativeMatrixJump (J i)) μ)
    (hG : Integrable (fun i=>criticalDissipativeMatrixConj (J i)) μ)
    (hK : Integrable (fun i=>(J i)ᴴ*J i) μ)
    (t : ℝ) (ht : 0≤t) :
    ‖criticalDissipativeEndExp (t•∫ i,criticalAuxDarkJump (exteriorLRPairedMap s (J i)) ∂μ)‖≤1 := by
  let F := criticalDissipativePairedConjugation s
  let C := criticalDissipativePairedConjugationCLM s
  let D := ∫ i,criticalDissipativeMatrixJump (J i) ∂μ
  have hD : F D=∫ i,criticalAuxDarkJump (exteriorLRPairedMap s (J i)) ∂μ := by
    change C (∫ i,criticalDissipativeMatrixJump (J i) ∂μ)=_
    have he := ContinuousLinearMap.integral_comp_comm (𝕜:=ℝ)
      (E:=CriticalMatrixEnd (SpinConfig (s×Bool)))
      (Fₗ:=CriticalPairedOp s→L[ℂ]CriticalPairedOp s) (C.restrictScalars ℝ) hJ
    change (∫ i,C (criticalDissipativeMatrixJump (J i)) ∂μ)=C (∫ i,criticalDissipativeMatrixJump (J i) ∂μ) at he
    rw [←he]
    apply integral_congr_ae
    exact Eventually.of_forall fun i=>criticalDissipativePairedConjugation_jump (J i)
  have hE := criticalDissipativePairedConj_exp (s:=s) (t•D)
  change F (exp (t•D))=criticalDissipativeEndExp (F (t•D)) at hE
  have htD : F (t•D)=t•F D := by
    change F ((t:ℂ)•D)=(t:ℂ)•F D
    exact map_smul F _ _
  rw [htD,hD] at hE
  rw [←hE]
  exact (criticalDissipativePairedConjugation_norm_le _).trans
    (criticalDissipativeIntegralExp_norm_le_one μ J hJ hG hK t ht)

theorem criticalDissipativePairedSumIntegralExp_norm_le_one {c : Type*}
    (S : Finset c) (μ : c→Measure I) (J : c→I→SpinCutMatrix (s×Bool))
    (hJ : ∀ x,Integrable (fun i=>criticalDissipativeMatrixJump (J x i)) (μ x))
    (hG : ∀ x,Integrable (fun i=>criticalDissipativeMatrixConj (J x i)) (μ x))
    (hK : ∀ x,Integrable (fun i=>(J x i)ᴴ*J x i) (μ x))
    (t : ℝ) (ht : 0≤t) :
    ‖criticalDissipativeEndExp (t•∑ x∈S,∫ i,criticalAuxDarkJump (exteriorLRPairedMap s (J x i)) ∂μ x)‖≤1 := by
  let F := criticalDissipativePairedConjugation s
  let C := criticalDissipativePairedConjugationCLM s
  let D := ∑ x∈S,∫ i,criticalDissipativeMatrixJump (J x i) ∂μ x
  have hCenter (x : c) : F (∫ i,criticalDissipativeMatrixJump (J x i) ∂μ x)=
      ∫ i,criticalAuxDarkJump (exteriorLRPairedMap s (J x i)) ∂μ x := by
    change C (∫ i,criticalDissipativeMatrixJump (J x i) ∂μ x)=_
    have he := ContinuousLinearMap.integral_comp_comm (𝕜:=ℝ)
      (E:=CriticalMatrixEnd (SpinConfig (s×Bool)))
      (Fₗ:=CriticalPairedOp s→L[ℂ]CriticalPairedOp s) (C.restrictScalars ℝ) (hJ x)
    change (∫ i,C (criticalDissipativeMatrixJump (J x i)) ∂μ x)=
      C (∫ i,criticalDissipativeMatrixJump (J x i) ∂μ x) at he
    rw [←he]
    apply integral_congr_ae
    exact Eventually.of_forall fun i=>criticalDissipativePairedConjugation_jump (J x i)
  have hD : F D=∑ x∈S,∫ i,criticalAuxDarkJump (exteriorLRPairedMap s (J x i)) ∂μ x := by
    unfold D
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _=>hCenter x
  have hE := criticalDissipativePairedConj_exp (s:=s) (t•D)
  change F (exp (t•D))=criticalDissipativeEndExp (F (t•D)) at hE
  have htD : F (t•D)=t•F D := by
    change F ((t:ℂ)•D)=(t:ℂ)•F D
    exact map_smul F _ _
  rw [htD,hD] at hE
  rw [←hE]
  exact (criticalDissipativePairedConjugation_norm_le _).trans
    (criticalDissipativeSumIntegralExp_norm_le_one S μ J hJ hG hK t ht)

end TFIMCKG
