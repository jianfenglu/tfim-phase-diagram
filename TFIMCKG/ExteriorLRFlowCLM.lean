module
public import TFIMCKG.ExteriorLRSupportedFlow

/-! Transport the verified matrix-coordinate ODE and the actual doubled
support predicates without altering the norm or finite overlap kernel. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {ι j : Type*} [Fintype ι] [DecidableEq ι] [Fintype j]

abbrev ExteriorLROp (ι : Type*) [Fintype ι] :=
  ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι

theorem exterior_lr_clm_flow_kernel
    (U T : ℝ→ExteriorLROp ι) (Φ : j→ℝ→ExteriorLROp ι)
    (Z : j→Finset ι) (J : j→ℝ) (hJ : ∀a,0≤J a)
    (hU0 : U 0=1)
    (hU : ∀s∈Icc (0:ℝ) 1,HasDerivWithinAt U (T s*U s) (Icc (0:ℝ) 1) s)
    (hUnit : ∀s∈Icc (0:ℝ) 1,star (U s)*U s=1 ∧ U s*star (U s)=1)
    (hSum : ∀s∈Icc (0:ℝ) 1,T s=∑a,Φ a s)
    (hΦc : ∀a,ContinuousOn (Φ a) (Icc (0:ℝ) 1))
    (hΦs : ∀a,∀s∈Icc (0:ℝ) 1,star (Φ a s)=-Φ a s)
    (hΦn : ∀a,∀s∈Icc (0:ℝ) 1,‖Φ a s‖≤J a)
    (hΦloc : ∀a,∀s∈Icc (0:ℝ) 1,exteriorDoubledLocalCLM (Z a:Set ι) (Φ a s))
    (F : ι→ι→ℝ) (I C : ℝ) (hI : 0≤I) (hC : 1≤C) (hF : ∀u v,0≤F u v)
    (hDom : ∀u v,(∑ a,if u∈Z a ∧ v∈Z a then J a else 0)≤I*F u v)
    (hConv : ∀u v,(∑ w,F u w*F w v)≤C*F u v)
    (X Y : Finset ι) (hXY : Disjoint X Y) (A B : ExteriorLROp ι)
    (hA : exteriorDoubledLocalCLM (X:Set ι) A)
    (hB : exteriorDoubledLocalCLM (Y:Set ι) B)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ‖(star (U t)*A*U t)*B-B*(star (U t)*A*U t)‖≤
      (2*‖A‖*‖B‖)*(Real.exp (2*t*I*C)*(∑ u∈X,∑v∈Y,F u v)) := by
  let e := exteriorLRMatrixMap ι
  let eL : ExteriorLROp ι→L[ℂ] ExteriorLRDoubledMatrix ι :=
    e.symm.toAlgEquiv.toLinearMap.toContinuousLinearMap
  let Um s := e.symm (U s)
  let Tm s := e.symm (T s)
  let Φm a s := e.symm (Φ a s)
  have hnorm (A : ExteriorLROp ι) : ‖e.symm A‖=‖A‖ := by
    rw [←exterior_lr_matrix_map_norm,e.apply_symm_apply]
  have hU0m : Um 0=1 := by unfold Um; rw [hU0,map_one]
  have hUm (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivWithinAt Um (Tm s*Um s) (Icc (0:ℝ) 1) s := by
    have hd := (eL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hU s hs)
    change HasDerivWithinAt Um (e.symm (T s*U s)) (Icc (0:ℝ) 1) s at hd
    rwa [map_mul] at hd
  have hUnitm (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      (Um s)ᴴ*Um s=1 ∧ Um s*(Um s)ᴴ=1 := by
    change star (e.symm (U s))*e.symm (U s)=1 ∧ e.symm (U s)*star (e.symm (U s))=1
    rw [←map_star,←map_mul,←map_mul,(hUnit s hs).1,(hUnit s hs).2,map_one]
    exact ⟨rfl,rfl⟩
  have hSumm (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : Tm s=∑a,Φm a s := by
    unfold Tm Φm
    rw [hSum s hs,map_sum]
  have hΦcm (a : j) : ContinuousOn (Φm a) (Icc (0:ℝ) 1) :=
    eL.continuous.comp_continuousOn (hΦc a)
  have hΦsm (a : j) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : (Φm a s)ᴴ=-Φm a s := by
    change star (e.symm (Φ a s))=-e.symm (Φ a s)
    rw [←map_star,hΦs a s hs,map_neg]
  have hΦnm (a : j) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖Φm a s‖≤J a := by
    simpa only [Φm,hnorm] using hΦn a s hs
  have hΦlm (a : j) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      exteriorDoubledLocalCLM (Z a:Set ι) (e (Φm a s)) := by
    simpa only [Φm,e.apply_symm_apply] using hΦloc a s hs
  have hAm : exteriorDoubledLocalCLM (X:Set ι) (e (e.symm A)) := by rwa [e.apply_symm_apply]
  have hBm : exteriorDoubledLocalCLM (Y:Set ι) (e (e.symm B)) := by rwa [e.apply_symm_apply]
  have hh := exterior_lr_supported_matrix_flow_kernel Um Tm Φm Z J hJ hU0m hUm hUnitm
    hSumm hΦcm hΦsm hΦnm hΦlm F I C hI hC hF hDom hConv X Y hXY
    (e.symm A) (e.symm B) hAm hBm ht
  have he : exteriorLRComm (exteriorLRHeis (Um t) (e.symm A)) (e.symm B)=
      e.symm ((star (U t)*A*U t)*B-B*(star (U t)*A*U t)) := by
    simp only [exteriorLRComm,exteriorLRHeis,Um,map_sub,map_mul,map_star]
    rfl
  simpa only [he,hnorm] using hh

end TFIMCKG
