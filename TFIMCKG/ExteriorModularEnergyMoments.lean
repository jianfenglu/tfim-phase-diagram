module
public import TFIMCKG.ExteriorModularCoordinates

/-! Exact first and negative exponential moments in the physical eigenbasis,
and the uniform fourth moment of the actual modular state. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Kronecker
variable {n i o : Type*} [Fintype n] [DecidableEq n] [Fintype i] [DecidableEq i] [Nonempty i]
    [Fintype o] [DecidableEq o] [Nonempty o]

theorem exteriorModular_mass (r : FaithfulDensityMatrix n) (A : Matrix n n ℂ) :
    ∑j,∑k,exteriorModularWeight r A j k=cutHSNorm (A*CFC.sqrt r.matrix)^2 := by
  let U := (exteriorEigenbasis r : Matrix n n ℂ)
  let B := exteriorBasisEntry r A
  let D := Matrix.diagonal (fun j => (Real.sqrt (exteriorEigenvalues r j):ℂ))
  have hv : Uᴴ*U=1 := Unitary.coe_star_mul_self (exteriorEigenbasis r)
  have hid : A*CFC.sqrt r.matrix=U*(B*D)*Uᴴ := by
    rw [exteriorEigenbasis_sqrt,←exteriorBasis_restore r A]
    change (U*B*Uᴴ)*(U*D*Uᴴ)=_
    rw [show (U*B*Uᴴ)*(U*D*Uᴴ)=U*(B*(Uᴴ*U)*D)*Uᴴ by noncomm_ring,hv,mul_one]
  rw [hid,cutHSNorm_unitary_conjugation (exteriorEigenbasis r),cutHSNorm_sq,gaussianHSNormSq]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [D,Matrix.mul_diagonal,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (exteriorEigenvalues_pos r k).le,
    exteriorModularWeight,B,mul_comm]

theorem exteriorModular_positive_exp_moment (r : FaithfulDensityMatrix n) (A : Matrix n n ℂ) :
    ∑j,∑k,exteriorModularWeight r A j k*Real.exp (exteriorFrequency r j k)=cutHSNorm (CFC.sqrt r.matrix*A)^2 := by
  let U := (exteriorEigenbasis r : Matrix n n ℂ)
  let B := exteriorBasisEntry r A
  let D := Matrix.diagonal (fun j => (Real.sqrt (exteriorEigenvalues r j):ℂ))
  have hv : Uᴴ*U=1 := Unitary.coe_star_mul_self (exteriorEigenbasis r)
  have hid : CFC.sqrt r.matrix*A=U*(D*B)*Uᴴ := by
    rw [exteriorEigenbasis_sqrt,←exteriorBasis_restore r A]
    change (U*D*Uᴴ)*(U*B*Uᴴ)=_
    rw [show (U*D*Uᴴ)*(U*B*Uᴴ)=U*(D*(Uᴴ*U)*B)*Uᴴ by noncomm_ring,hv,mul_one]
  rw [hid,cutHSNorm_unitary_conjugation (exteriorEigenbasis r),cutHSNorm_sq,gaussianHSNormSq]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [(exteriorModular_exp_ratios r j k).1]
  simp only [D,Matrix.diagonal_mul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (exteriorEigenvalues_pos r j).le,exteriorModularWeight,B]
  field_simp [(exteriorEigenvalues_pos r k).ne']

theorem exteriorModular_negative_exp_moment (r : FaithfulDensityMatrix n) (A : Matrix n n ℂ) :
    let U := (exteriorEigenbasis r : Matrix n n ℂ)
    let Z := U*Matrix.diagonal (fun j => ((Real.sqrt (exteriorEigenvalues r j):ℂ)⁻¹))*Uᴴ
    ∑j,∑k,exteriorModularWeight r A j k*Real.exp (-exteriorFrequency r j k)=cutHSNorm (Z*A*r.matrix)^2 := by
  intro U Z
  let B := exteriorBasisEntry r A
  let D := Matrix.diagonal (fun j => (exteriorEigenvalues r j:ℂ))
  let P := Matrix.diagonal (fun j => ((Real.sqrt (exteriorEigenvalues r j):ℂ)⁻¹))
  have hi : Uᴴ*U=1 := Unitary.coe_star_mul_self (exteriorEigenbasis r)
  have hid : Z*A*r.matrix=U*(P*B*D)*Uᴴ := by
    rw [exteriorEigenbasis_density,←exteriorBasis_restore r A]
    change (U*P*Uᴴ)*(U*B*Uᴴ)*(U*D*Uᴴ)=_
    rw [show (U*P*Uᴴ)*(U*B*Uᴴ)*(U*D*Uᴴ)=U*(P*(Uᴴ*U)*B*(Uᴴ*U)*D)*Uᴴ by noncomm_ring,hi,mul_one,mul_one]
  rw [hid,cutHSNorm_unitary_conjugation (exteriorEigenbasis r),cutHSNorm_sq,gaussianHSNormSq]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [(exteriorModular_exp_ratios r j k).2]
  simp only [D,P,Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,mul_pow,norm_inv,inv_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (exteriorEigenvalues_pos r j).le,exteriorModularWeight,B]
  field_simp [(exteriorEigenvalues_pos r j).ne']

theorem exteriorMixture_modular_fourth_moment (ρ : FaithfulDensityMatrix (i×o)) {δ : ℝ}
    (hd : 0<δ) (hd₁ : δ≤1) (X : Matrix i i ℂ) (hX : ‖X‖≤1) :
    let r := exteriorMixture ρ δ hd hd₁
    let A := physicalIdleEmbedding (m:=o) X
    ∑j,∑k,exteriorModularWeight r A j k *(exteriorFrequency r j k)^4 ≤
      16*(Real.log (2+(Fintype.card i:ℝ)^2/δ))^4+384 := by
  intro r A
  let M := (Fintype.card i:ℝ)^2/δ
  have hM : 0≤M := div_nonneg (sq_nonneg _) hd.le
  let U := (exteriorEigenbasis r : Matrix (i×o) (i×o) ℂ)
  let Z := U*Matrix.diagonal (fun j => ((Real.sqrt (exteriorEigenvalues r j):ℂ)⁻¹))*Uᴴ
  obtain ⟨hZH,hZY⟩ := exteriorEigenbasis_inverse_sqrt r
  have hN : ‖A‖≤1 := by
    rw [show ‖A‖=‖X‖ from NonUnitalStarAlgHom.norm_map (physicalIdleEmbedding (m:=o)) physicalIdleEmbedding_injective X]
    exact hX
  have hY : cutHSNorm (CFC.sqrt r.matrix)=1 := by
    have hC : (CFC.sqrt r.matrix)ᴴ=CFC.sqrt r.matrix :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg r.matrix)).isHermitian.eq
    have h : cutHSNorm (CFC.sqrt r.matrix)^2=1 := by
      rw [cutHSNorm_sq,←Complex.ofReal_re (gaussianHSNormSq _),←trace_conjTranspose_mul_eq_gaussianHSNormSq,
        hC,CFC.sqrt_mul_sqrt_self _ r.posDef.posSemidef.nonneg,r.trace_one,Complex.one_re]
    nlinarith only [h,cutHSNorm_nonneg (CFC.sqrt r.matrix)]
  have hL : cutHSNorm (A*CFC.sqrt r.matrix)≤1 :=
    (cutHSNorm_mul_left _ _).trans (by simpa [hY] using hN)
  have hR : cutHSNorm (CFC.sqrt r.matrix*A)≤1 :=
    (cutHSNorm_mul_right _ _).trans (by simpa [hY] using hN)
  have hMinus : cutHSNorm (Z*A*r.matrix)^2≤M :=
    faithful_modular_inverse_hs_bound r A Z hZH hZY hM (exteriorMixture_contraction_domination ρ hd hd₁ X hX)
  have hPos : cutHSNorm (CFC.sqrt r.matrix*A)^2≤1 := by
    simpa using pow_le_pow_left₀ (cutHSNorm_nonneg _) hR 2
  have hw := modular_fourth_moment_bound
    (fun jk : (i×o)×(i×o) => exteriorModularWeight r A jk.1 jk.2)
    (fun jk : (i×o)×(i×o) => exteriorFrequency r jk.1 jk.2)
    (M:=1+M) (by positivity)
    (fun jk => mul_nonneg (exteriorEigenvalues_pos r jk.2).le (sq_nonneg _))
    (by rw [Fintype.sum_prod_type,exteriorModular_mass];simpa using pow_le_pow_left₀ (cutHSNorm_nonneg _) hL 2)
    (by
      rw [Fintype.sum_prod_type]
      simp only [mul_add,Finset.sum_add_distrib]
      rw [exteriorModular_positive_exp_moment r A,exteriorModular_negative_exp_moment r A]
      exact add_le_add hPos hMinus)
  rw [Fintype.sum_prod_type] at hw
  rw [show 1+(1+M)=2+M by ring] at hw
  exact hw

end TFIMCKG
