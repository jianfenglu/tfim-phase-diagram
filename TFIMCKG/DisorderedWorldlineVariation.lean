module
public import TFIMCKG.DisorderedWorldlineNormalize
/-! Equal-mesh version of the variation estimate. The trace-product
Hölder inequality is isolated as one explicit matrix-only supplier.
The spin path combinatorics and the normalization penalty are proved here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped BigOperators Classical Matrix Matrix.Norms.Operator

section
variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem disorderedRotatedWeight {M : ℕ} (T : Matrix A A ℂ)
    (w : Fin (M+1)→A) (j : Fin (M+1)) :
    disorderedMeshTransverseWeight T (fun k=>w (k+j))=disorderedMeshTransverseWeight T w := by
  unfold disorderedMeshTransverseWeight
  simp_rw [show ∀ k : Fin (M+1), k+1+j=k+j+1 by intro k; ac_rfl]
  exact Equiv.prod_comp (Equiv.addRight j) (fun k=>T (w k) (w (k+1)))

private theorem disorderedWeight_marked_eq_zero {M : ℕ} (T : Matrix A A ℂ)
    (F : A→ℂ) (j : Fin (M+1)) :
    (∑ w : Fin (M+1)→A, disorderedMeshTransverseWeight T w * F (w j)) =
      ∑ w : Fin (M+1)→A, disorderedMeshTransverseWeight T w * F (w 0) := by
  let e : (Fin (M+1)→A) ≃ (Fin (M+1)→A) :=
    (Equiv.addRight j).arrowCongr (Equiv.refl A) |>.symm
  apply Fintype.sum_equiv e
  intro w
  have he : e w=(fun k=>w (k+j)) := rfl
  rw [he,disorderedRotatedWeight]
  simp only [zero_add]

theorem disorderedWeight_marked_sum {M : ℕ} (T : Matrix A A ℂ)
    (F : A→ℂ) (j : Fin (M+1)) :
    (∑ w : Fin (M+1)→A, disorderedMeshTransverseWeight T w * F (w j)) =
      ∑ a : A, (T^(M+1)) a a * F a := by
  rw [disorderedWeight_marked_eq_zero]
  let e : A × (Fin M→A) ≃ (Fin (M+1)→A) := Fin.consEquiv (fun _=>A)
  simp_rw [matrix_pow_diag_eq_cyclic_sum,Finset.sum_mul]
  let v (p : A × (Fin M→A)) : ℂ :=
    (∏ t : Fin (M+1), T (Fin.cons (α:=fun _=>A) p.1 p.2 t)
      (Fin.cons (α:=fun _=>A) p.1 p.2 (t+1)))*F p.1
  change _ = ∑ x : A, ∑ i : Fin M→A,v (x,i)
  rw [←Fintype.sum_prod_type v]
  apply Fintype.sum_equiv e.symm
  intro w
  have he : Fin.cons (e.symm w).1 (e.symm w).2 = w := e.apply_symm_apply w
  change (_ * F (w 0)) = (disorderedMeshTransverseWeight T (Fin.cons (e.symm w).1 (e.symm w).2)) * F (e.symm w).1
  rw [he]
  rfl

end

variable {L M : ℕ}

theorem disorderedPhysicalTemporal_marked_sum (U : Finset (Site L)) (g : ℝ)
    (F : SpinConfig U→ℝ) (j : Fin (M+1)) :
    (∑ w : Fin (M+1)→SpinConfig U, disorderedPositiveTemporal g ((M:ℝ)+1)⁻¹ w * F (w j)) =
      Real.cosh g ^ U.card * ∑ a : SpinConfig U,F a := by
  let t := ((M:ℝ)+1)⁻¹
  let T := exp (t • disorderedMeshFlip U g)
  have hpow : T^(M+1) = exp ((1:ℝ) • disorderedMeshFlip U g) := by
    unfold T
    rw [←Matrix.exp_nsmul,←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    congr 2
    dsimp [t]
    push_cast
    field_simp
  have hD (a : SpinConfig U) : (T^(M+1)) a a = (Real.cosh g ^ U.card : ℝ) := by
    rw [hpow,disorderedMeshPhysical_transverse_entry U]
    simp [transverseKernelFactor,Finset.card_univ,Fintype.card_coe]
  have hT (w : Fin (M+1)→SpinConfig U) :
      disorderedMeshTransverseWeight T w = (disorderedPositiveTemporal g t w : ℂ) := by
    unfold T disorderedMeshTransverseWeight disorderedPositiveTemporal
    simp_rw [disorderedMeshPhysical_transverse_entry,Complex.ofReal_prod]
  have h := disorderedWeight_marked_sum T (fun a=>(F a:ℂ)) j
  simp_rw [hD,hT,←Complex.ofReal_mul,←Complex.ofReal_sum] at h
  rw [Finset.mul_sum]
  exact Complex.ofReal_injective h

/-- Pure matrix input for the equal-slice argument: the cyclic trace of
positive exponentials is bounded by the mean of their unscaled traces.
It is the manuscript's Schatten Hölder plus arithmetic–geometric mean
step, separated from the actual Trotter normalization. -/
def disorderedPhysicalBlockMeanBound (bnd : Boundary) (U : Finset (Site L)) (K g : ℝ)
    (V : SpinCutMatrix (SpinOutside U)) (M : ℕ) : Prop :=
  ∀ w : Fin (M+1)→SpinConfig U,
    let D := disorderedMeshDiagonal bnd U K g V
    let t := ((M:ℝ)+1)⁻¹
    ‖disorderedMeshExteriorWeight (fun a=>exp (t • D a)) w‖ ≤
      t * ∑ j, (exp (D (w j))).trace.re

theorem disorderedPhysicalMesh_abs_mass_le (bnd : Boundary) (U : Finset (Site L))
    (K g : ℝ) (hg : 0≤g) (V : SpinCutMatrix (SpinOutside U)) (M : ℕ)
    (hBound : disorderedPhysicalBlockMeanBound bnd U K g V M) :
    let t := ((M:ℝ)+1)⁻¹
    let D := disorderedMeshDiagonal bnd U K g V
    (∑ w : Fin (M+1)→SpinConfig U, ‖disorderedMeshTransverseWeight
      (exp (t • disorderedMeshFlip U g)) w * disorderedMeshExteriorWeight
      (fun a=>exp (t • D a)) w‖) ≤
      Real.cosh g ^ U.card * partitionFunction (-(Matrix.blockDiagonal D)) := by
  intro t D
  let Z (a : SpinConfig U) := (exp (D a)).trace.re
  let T := disorderedPositiveTemporal (s:=U) (M:=M) g t
  have hT (w : Fin (M+1)→SpinConfig U) :
      disorderedMeshTransverseWeight (exp (t • disorderedMeshFlip U g)) w = (T w:ℂ) := by
    unfold disorderedMeshTransverseWeight T disorderedPositiveTemporal
    simp_rw [disorderedMeshPhysical_transverse_entry,Complex.ofReal_prod]
  have hZ : partitionFunction (-(Matrix.blockDiagonal D))=∑ a,Z a := by
    unfold partitionFunction gibbsWeight
    rw [neg_neg,Matrix.exp_blockDiagonal,Matrix.trace_blockDiagonal,Complex.re_sum]
    exact Finset.sum_congr rfl (fun a _=>congrArg (fun X : SpinCutMatrix (SpinOutside U)=>X.trace.re) (Pi.coe_exp D a))
  have hPos (w : Fin (M+1)→SpinConfig U) : 0≤T w :=
    disorderedPositiveTemporal_nonneg g t hg (by dsimp [t]; positivity) w
  calc
    _ ≤ ∑ w : Fin (M+1)→SpinConfig U, T w * (t * ∑ j,Z (w j)) := by
      apply Finset.sum_le_sum
      intro w _
      rw [hT,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hPos w)]
      exact mul_le_mul_of_nonneg_left (hBound w) (hPos w)
    _ = t * ∑ j : Fin (M+1), ∑ w : Fin (M+1)→SpinConfig U,T w * Z (w j) := by
      simp_rw [←mul_assoc,mul_comm (T _) t,mul_assoc,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      have H (j : Fin (M+1)) : (∑ w : Fin (M+1)→SpinConfig U,T w * Z (w j)) =
          Real.cosh g ^ U.card * ∑ a, Z a := disorderedPhysicalTemporal_marked_sum U g Z j
      simp_rw [H,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      rw [←mul_assoc,inv_mul_cancel₀ (by positivity : ((M:ℝ)+1)≠0),one_mul,hZ]

end TFIMCKG
