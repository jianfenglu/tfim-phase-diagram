module
public import TFIMCKG.DisorderedSameMeshNormalizer
public import TFIMCKG.DisorderedWorldlineSharpVariation
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
/-! One-mesh variation bound for a positive exterior transfer family,
at the exact finite denominator of that same unregrouped transfer. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Classical

variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

theorem disordered_mixedPositive_trace_mean {A : Type*} [Fintype A] [DecidableEq A]
    (D : A→Matrix E E ℂ) (hD : ∀ a,(D a).PosDef) (M : ℕ)
    (w : Fin (M+1)→A) :
    ‖disorderedMeshExteriorWeight D w‖≤
      ((M:ℝ)+1)⁻¹ * ∑ j : Fin (M+1),((D (w j))^(M+1)).trace.re := by
  let T := ((M:ℝ)+1)⁻¹
  let H (j : Fin (M+1)) := (M+1:ℕ) • CFC.log (D (w j))
  have hH (j : Fin (M+1)) : (H j).IsHermitian := by
    unfold H
    rw [←Nat.cast_smul_eq_nsmul ℝ]
    exact (show (CFC.log (D (w j))).IsHermitian from IsSelfAdjoint.log).smul
      (by simp [IsSelfAdjoint])
  have hExp (j : Fin (M+1)) : exp (H j)=(D (w j))^(M+1) := by
    unfold H
    rw [Matrix.exp_nsmul,CFC.exp_log _ (hD _).isStrictlyPositive]
  have hScaled (j : Fin (M+1)) : exp ((T:ℂ) • H j)=D (w j) := by
    have hReal : (T:ℂ) • H j = T • H j := by
      ext x y
      simp [Matrix.smul_apply, Complex.real_smul,smul_eq_mul]
    rw [hReal,show T • H j=CFC.log (D (w j)) from ?_,
      CFC.exp_log _ (hD _).isStrictlyPositive]
    unfold H
    rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul,Nat.cast_add,Nat.cast_one]
    simp [T,inv_mul_cancel₀ (by positivity : ((M:ℝ)+1)≠0)]
  have hT : (fun _ : Fin (M+1)=>T)∈stdSimplex ℝ (Fin (M+1)) := by
    refine ⟨fun _=>by dsimp [T];positivity,?_⟩
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_inv_cancel₀ (by positivity)
  have h := disorderedTrace_hermitian_product_le_arithmetic H hH _ hT
  have hh : disorderedMeshExteriorWeight D w =
      disorderedTraceMatrixProduct H (fun _=>(T:ℂ)) := by
    unfold disorderedTraceMatrixProduct
    simp_rw [hScaled]
    exact (disorderedOrderedProduct_trace M (fun j=>D (w j))).symm
  rw [hh]
  simp_rw [hExp,←Finset.mul_sum] at h
  exact h

theorem disorderedSameMesh_transverse_entry (U : Type*) [Fintype U] [DecidableEq U]
    (g t : ℝ) (a a' : SpinConfig U) :
    exp (t • disorderedMeshFlip U g) a a' =
      ((∏ x : U, transverseKernelFactor (t*g) (a x) (a' x):ℝ):ℂ) := by
  have h : t • disorderedMeshFlip U g = ∑ x ∈ (Finset.univ : Finset U), ((t*g:ℝ):ℂ) • pauliX x := by
    unfold disorderedMeshFlip
    rw [show t • ((g:ℂ) • ∑ x : U, pauliX x) = (((t:ℂ)*g):ℂ) • ∑ x : U, pauliX x by
      ext i j; simp [Complex.real_smul,mul_assoc]]
    rw [Finset.smul_sum,Complex.ofReal_mul]
  rw [h,transverseExp_partial_apply]
  simp

theorem disorderedSameMeshTemporal_marked_sum {M : ℕ} (U : Type*) [Fintype U] [DecidableEq U] (g : ℝ)
    (F : SpinConfig U→ℝ) (j : Fin (M+1)) :
    (∑ w : Fin (M+1)→SpinConfig U, disorderedPositiveTemporal g ((M:ℝ)+1)⁻¹ w * F (w j)) =
      Real.cosh g ^ Fintype.card U * ∑ a : SpinConfig U,F a := by
  let t := ((M:ℝ)+1)⁻¹
  let T := exp (t • disorderedMeshFlip U g)
  have hpow : T^(M+1) = exp ((1:ℝ) • disorderedMeshFlip U g) := by
    unfold T
    rw [←Matrix.exp_nsmul,←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    congr 2
    dsimp [t]
    push_cast
    field_simp
  have hD (a : SpinConfig U) : (T^(M+1)) a a = (Real.cosh g ^ Fintype.card U : ℝ) := by
    rw [hpow,disorderedSameMesh_transverse_entry U]
    simp [transverseKernelFactor,Finset.card_univ]
  have hT (w : Fin (M+1)→SpinConfig U) :
      disorderedMeshTransverseWeight T w = (disorderedPositiveTemporal g t w : ℂ) := by
    unfold T disorderedMeshTransverseWeight disorderedPositiveTemporal
    simp_rw [disorderedSameMesh_transverse_entry,Complex.ofReal_prod]
  have h := disorderedWeight_marked_sum T (fun a=>(F a:ℂ)) j
  simp_rw [hD,hT,←Complex.ofReal_mul,←Complex.ofReal_sum] at h
  rw [Finset.mul_sum]
  exact Complex.ofReal_injective h

theorem disorderedSameMesh_abs_mass_le (W : Type*) [Fintype W] [DecidableEq W]
    (D : SpinConfig W→Matrix E E ℂ) (hD : ∀ s,(D s).PosDef)
    (g : ℝ) (hg : 0≤g) (M : ℕ) :
    let t := ((M:ℝ)+1)⁻¹
    let T := exp (t • disorderedMeshFlip W g)
    (∑ w : Fin (M+1)→SpinConfig W,
        ‖disorderedMeshTransverseWeight T w * disorderedMeshExteriorWeight D w‖) ≤
      Real.cosh g ^ Fintype.card W * ∑ s,((D s)^(M+1)).trace.re := by
  intro t T
  let Z (s : SpinConfig W) := ((D s)^(M+1)).trace.re
  let P := disorderedPositiveTemporal (s:=W) (M:=M) g t
  have hT (w : Fin (M+1)→SpinConfig W) : disorderedMeshTransverseWeight T w=(P w:ℂ) := by
    unfold T P disorderedMeshTransverseWeight disorderedPositiveTemporal
    simp_rw [disorderedSameMesh_transverse_entry,Complex.ofReal_prod]
  have hP (w : Fin (M+1)→SpinConfig W) : 0≤P w :=
    disorderedPositiveTemporal_nonneg g t hg (by dsimp [t];positivity) w
  calc
    _ ≤ ∑ w : Fin (M+1)→SpinConfig W,P w*(t * ∑ j,Z (w j)) := by
      apply Finset.sum_le_sum
      intro w _
      rw [hT,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hP w)]
      exact mul_le_mul_of_nonneg_left (disordered_mixedPositive_trace_mean D hD M w) (hP w)
    _ = t*∑ j : Fin (M+1),∑ w : Fin (M+1)→SpinConfig W,P w*Z (w j) := by
      simp_rw [←mul_assoc,mul_comm (P _) t,mul_assoc,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      have H (j : Fin (M+1)) : (∑ w : Fin (M+1)→SpinConfig W,P w*Z (w j))=
          Real.cosh g^Fintype.card W*∑ s,Z s := disorderedSameMeshTemporal_marked_sum W g Z j
      simp_rw [H,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      rw [←mul_assoc,inv_mul_cancel₀ (by positivity : ((M:ℝ)+1)≠0),one_mul]

theorem disorderedSameMesh_normalized_variation (W : Type*) [Fintype W] [DecidableEq W]
    (D : SpinConfig W→Matrix E E ℂ) (hD : ∀ s,(D s).PosDef)
    (g : ℝ) (hg : 0≤g) (M : ℕ) :
    let t := ((M:ℝ)+1)⁻¹
    let T := exp (t • disorderedMeshFlip W g)
    let Z := ((disorderedMeshFactor D T)^(M+1)).trace
    (∑ w : Fin (M+1)→SpinConfig W,‖(disorderedMeshTransverseWeight T w*
       disorderedMeshExteriorWeight D w)/Z‖)≤Real.cosh g ^ Fintype.card W := by
  intro t T Z
  let c := Real.cosh (g*t)^Fintype.card W
  have hc : 1≤c := one_le_pow₀ (Real.one_le_cosh _)
  have hDiag (s : SpinConfig W) : T s s=(c:ℂ) := by
    unfold c T
    rw [disorderedSameMesh_transverse_entry]
    simp [transverseKernelFactor,Finset.card_univ,Fintype.card_coe,mul_comm]
  have hT : T.PosSemidef := by
    have hHerm : (t • disorderedMeshFlip W g).IsHermitian :=
      (disorderedMeshFlip_hermitian g).smul (by simp [IsSelfAdjoint])
    simpa only [T,gibbsWeight,neg_neg] using
      (gibbsWeight_posDef (-(t • disorderedMeshFlip W g)) hHerm.neg).posSemidef
  have hLow := (disorderedSameMesh_norm_lower D (fun s=>(hD s).posSemidef)
    T hT c hc hDiag (M+1)).trans (Complex.re_le_norm Z)
  have hsum : 0<∑ s,((D s)^(M+1)).trace.re := by
    have hf (s : SpinConfig W) : 0<((D s)^(M+1)).trace.re := by
      rw [disorderedTracePower_spectrum _ (hD s).isHermitian]
      exact Finset.sum_pos (fun j _=>pow_pos ((hD s).eigenvalues_pos j) _) Finset.univ_nonempty
    exact Finset.sum_pos (fun s _=>hf s) Finset.univ_nonempty
  simp_rw [norm_div,←Finset.sum_div]
  apply (div_le_iff₀ (hsum.trans_le hLow)).mpr
  exact (disorderedSameMesh_abs_mass_le W D hD g hg M).trans
    (mul_le_mul_of_nonneg_left hLow (pow_nonneg (Real.cosh_pos _).le _))

end TFIMCKG
