module
public import TFIMCKG.DisorderedPathBridgeExact
public import TFIMCKG.DisorderedTraceOrderedPath
/-! Mesh-uniform expected flip count on the true independent reference
circle. A marked fine edge uses the same cyclic transfer with that one
matrix entry forced off diagonal. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix Classical

def disorderedCircleWeight {M : ℕ} (δ : ℝ) (w : Fin (M+1)→Bool) : ℝ :=
  ∏ i,disorderedSingleSpinTransfer δ (w i) (w (i+1))

def disorderedCircleOffTransfer (δ : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of (fun a b=>if a≠b then Real.sinh δ else 0)

theorem disorderedCircleWeight_mark_zero (M : ℕ) (δ : ℝ) :
    (∑ w : Fin (M+1)→Bool, if w 0 ≠ w ((0:Fin (M+1))+1)
        then disorderedCircleWeight δ w else 0) =
      2*Real.sinh δ * Real.sinh ((M:ℝ)*δ) := by
  let T : Matrix Bool Bool ℝ := disorderedSingleSpinTransfer δ
  let S : Matrix Bool Bool ℝ := disorderedCircleOffTransfer δ
  let A := fun i : Fin (M+1)=>if i=0 then S.map (fun t : ℝ=>(t:ℂ)) else T.map (fun t : ℝ=>(t:ℂ))
  have hHead : A 0 = S.map (fun t : ℝ=>(t:ℂ)) := by simp [A]
  have hTail : ∀ i : Fin M, A i.succ=T.map (fun t : ℝ=>(t:ℂ)) := by simp [A]
  have hProd : ((List.finRange (M+1)).map A).prod =
      (S.map (fun t : ℝ=>(t:ℂ))) * (T.map (fun t : ℝ=>(t:ℂ)))^M := by
    rw [List.finRange_succ,List.map_cons,List.prod_cons,List.map_map,hHead]
    congr 1
    rw [show A ∘ Fin.succ = fun _ : Fin M=>T.map (fun t : ℝ=>(t:ℂ)) from funext hTail]
    simp
  have hTr := disorderedOrderedProduct_trace M A
  rw [hProd] at hTr
  have hRHS : (∑ w : Fin (M+1)→Bool, ∏ i,A i (w i) (w (i+1))) =
      (((∑ w : Fin (M+1)→Bool, if w 0 ≠ w ((0:Fin (M+1))+1)
        then disorderedCircleWeight δ w else 0):ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [Fin.prod_univ_succ,hHead]
    simp only [hTail,Matrix.map_apply]
    by_cases hw : w 0 ≠ w ((0:Fin (M+1))+1)
    · simp only [zero_add] at hw
      rw [ite_eq_left (by simpa only [zero_add] using hw)]
      unfold disorderedCircleWeight
      rw [Fin.prod_univ_succ,Complex.ofReal_mul,Complex.ofReal_prod]
      congr 1
      simp [S,disorderedCircleOffTransfer,disorderedSingleSpinTransfer,
        transverseKernelFactor,hw]
    · simp only [zero_add] at hw
      rw [ite_eq_right (by simpa only [zero_add] using hw)]
      simp [S,disorderedCircleOffTransfer,hw]
  rw [hRHS] at hTr
  apply Complex.ofReal_injective
  rw [←hTr]
  have hT : (T.map (fun t : ℝ=>(t:ℂ)))^M = (T^M).map (fun t : ℝ=>(t:ℂ)) := by
    exact (map_pow (RingHom.mapMatrix Complex.ofRealHom) T M).symm
  rw [hT]
  have hMul :
      ((S*T^M).map (fun t:ℝ=>(t:ℂ))) = S.map (fun t:ℝ=>(t:ℂ)) * (T^M).map (fun t:ℝ=>(t:ℂ)) :=
    map_mul (RingHom.mapMatrix Complex.ofRealHom) _ _
  rw [←hMul]
  change (((S * T^M).map (fun t : ℝ=>(t:ℂ))).trace) = _
  change (((S * disorderedSingleSpinTransfer δ ^ M).map (fun t : ℝ=>(t:ℂ))).trace)=_
  rw [disorderedSingleSpinTransfer_pow]
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_bool,S,disorderedCircleOffTransfer,
    disorderedSingleSpinTransfer,transverseKernelFactor]
  ring

theorem disorderedCircleWeight_mark_le (M : ℕ) (δ : ℝ) (hδ : 0≤δ) :
    (∑ w : Fin (M+1)→Bool, if w 0 ≠ w ((0:Fin (M+1))+1)
        then disorderedCircleWeight δ w else 0) /
      (2*Real.cosh (((M:ℝ)+1)*δ)) ≤ δ*Real.tanh (((M:ℝ)+1)*δ) := by
  rw [disorderedCircleWeight_mark_zero,Real.tanh_eq_sinh_div_cosh]
  have hcos : 0<Real.cosh (((M:ℝ)+1)*δ) := Real.cosh_pos _
  have h₁ := disordered_sinh_le_mul_cosh hδ
  have h₂ : 0≤Real.sinh ((M:ℝ)*δ) := Real.sinh_nonneg_iff.mpr (by positivity)
  have h₃ : Real.cosh δ*Real.sinh ((M:ℝ)*δ) ≤ Real.sinh (((M:ℝ)+1)*δ) := by
    rw [add_mul,one_mul,Real.sinh_add,mul_comm (Real.cosh δ)]
    exact le_add_of_nonneg_right (mul_nonneg (Real.cosh_pos _).le (Real.sinh_nonneg_iff.mpr hδ))
  have h4 := (mul_le_mul_of_nonneg_right h₁ h₂).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h₃ hδ)
  calc
    _ = (Real.sinh δ*Real.sinh ((M:ℝ)*δ))/Real.cosh (((M:ℝ)+1)*δ) := by
      field_simp
    _ ≤ (δ*Real.sinh (((M:ℝ)+1)*δ))/Real.cosh (((M:ℝ)+1)*δ) :=
      (div_le_div_iff_of_pos_right hcos).mpr h4
    _ = _ := mul_div_assoc _ _ _

end TFIMCKG
