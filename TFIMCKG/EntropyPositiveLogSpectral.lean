module
public import TFIMCKG.EntropyPositiveLogDerivative
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-! The compact resolvent integral equals the actual real CFC logarithm
on every positive definite reference. Only one fixed eigenbasis is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Topology Matrix Matrix.Norms.L2Operator ComplexOrder Interval

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem entropyPositiveLog_spectrum_pos {A : Matrix n n ℂ} (hA : A.PosDef)
    {x : ℝ} (hx : x ∈ spectrum ℝ A) : 0<x := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i,rfl⟩ := hx
  exact hA.eigenvalues_pos i

private theorem entropyPositiveLog_cfc_sub_one {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc (fun x : ℝ=>x-1) A=A-1 := by
  simpa only [id_eq,Pi.one_apply,cfc_id' ℝ A hA.isSelfAdjoint,
    cfc_const_one (R:=ℝ) (a:=A) (ha:=hA.isSelfAdjoint)] using cfc_sub id (1:ℝ→ℝ) A

theorem entropyPositiveLog_cfc_denom {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : ℝ) :
    cfc (fun x : ℝ=>1+u*(x-1)) A=entropyPositiveLogDenom A u := by
  have hS := entropyPositiveLog_cfc_sub_one hA
  have hc : Continuous (fun x : ℝ=>u*(x-1)) := by fun_prop
  rw [cfc_const_add 1 (fun x : ℝ=>u*(x-1)) A hc.continuousOn (ha:=hA.isSelfAdjoint),
    cfc_const_mul u (fun x : ℝ=>x-1) A,hS]
  simp [entropyPositiveLogDenom,Algebra.algebraMap_eq_smul_one]

theorem entropyPositiveLog_denom_isUnit {A : Matrix n n ℂ} (hA : A.PosDef)
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : IsUnit (entropyPositiveLogDenom A u) := by
  rw [←entropyPositiveLog_cfc_denom hA.isHermitian]
  apply (isUnit_cfc_iff _ _ (ha:=hA.isHermitian.isSelfAdjoint)).mpr
  exact fun x hx=>(entropyPositiveLogDenom_pos (entropyPositiveLog_spectrum_pos hA hx) hu).ne'

theorem entropyPositiveLog_cfc_integrand {A : Matrix n n ℂ} (hA : A.PosDef)
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    cfc (fun x : ℝ=>entropyPositiveLogIntegrand x u) A=entropyPositiveLogMatrixIntegrand A u := by
  let f : ℝ→ℝ := fun x=>x-1
  let g : ℝ→ℝ := fun x=>1+u*(x-1)
  have hg : Continuous g := by unfold g; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  have hgs (x : ℝ) (hx : x∈spectrum ℝ A) : g x≠0 :=
    (entropyPositiveLogDenom_pos (entropyPositiveLog_spectrum_pos hA hx) hu).ne'
  have hInv : cfc (fun x : ℝ=>(g x)⁻¹) A = Ring.inverse (entropyPositiveLogDenom A u) := by
    rw [cfc_inv g A hgs hg.continuousOn hA.isHermitian.isSelfAdjoint]
    exact congrArg Ring.inverse (entropyPositiveLog_cfc_denom hA.isHermitian u)
  change cfc (fun x : ℝ=>f x / g x) A=_
  simp only [div_eq_mul_inv]
  rw [cfc_mul f (fun x=> (g x)⁻¹) A hf.continuousOn
    (hg.continuousOn.inv₀ hgs),hInv]
  unfold entropyPositiveLogMatrixIntegrand f
  rw [entropyPositiveLog_cfc_sub_one hA.isHermitian]

theorem entropyPositiveLog_cfc_eq_integral {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc Real.log A=∫u in (0:ℝ)..1,entropyPositiveLogMatrixIntegrand A u := by
  let p := hA.isHermitian
  let U : Matrix n n ℂ := p.eigenvectorUnitary
  let D : (n→ℂ) →ₗ[ℂ] Matrix n n ℂ :=
    ⟨⟨Matrix.diagonal,fun x y=>(Matrix.diagonal_add x y).symm⟩,Matrix.diagonal_smul⟩
  let E : (n→ℂ) →L[ℂ] Matrix n n ℂ :=
    ((LinearMap.mulLeftRight ℂ (U,Uᴴ)).comp D).toContinuousLinearMap
  let z (u : ℝ) (i : n) : ℂ := (entropyPositiveLogIntegrand (p.eigenvalues i) u : ℝ)
  have hZ : ContinuousOn z (uIcc (0:ℝ) 1) := by
    apply continuousOn_pi.mpr
    intro i
    exact Complex.continuous_ofReal.comp_continuousOn (entropyPositiveLogIntegrand_continuousOn (hA.eigenvalues_pos i))
  have hI : IntervalIntegrable z volume 0 1 := hZ.intervalIntegrable
  have hE (f : ℝ→ℝ) : E (fun i=>(f (p.eigenvalues i):ℂ))=cfc f A := by
    rw [p.cfc_eq f,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  have hVec : (∫u in (0:ℝ)..1,z u)=fun i=>(Real.log (p.eigenvalues i):ℂ) := by
    funext i
    let pr : (n→ℂ)→L[ℂ]ℂ := ContinuousLinearMap.proj i
    change pr (∫u in (0:ℝ)..1,z u)=_
    rw [←pr.intervalIntegral_comp_comm hI]
    change (∫u in (0:ℝ)..1,(entropyPositiveLogIntegrand (p.eigenvalues i) u:ℂ))=_
    rw [intervalIntegral.integral_ofReal,←entropyPositiveLog_eq_integral (hA.eigenvalues_pos i)]
  calc
    _ = E (fun i=>(Real.log (p.eigenvalues i):ℂ)) := (hE _).symm
    _ = ∫u in (0:ℝ)..1,E (z u) := by rw [E.intervalIntegral_comp_comm hI,hVec]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : u ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hu
      exact (hE (fun x=>entropyPositiveLogIntegrand x u)).trans (entropyPositiveLog_cfc_integrand hA hu')

end TFIMCKG
