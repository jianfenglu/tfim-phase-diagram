module
public import TFIMCKG.ExteriorModularEnergyMoments

/-! The weighted second-order modular remainder at the actual mixed
state in (4.8). The exterior condition number does not enter. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
variable {n i o : Type*} [Fintype n] [DecidableEq n] [Fintype i] [DecidableEq i] [Nonempty i]
    [Fintype o] [DecidableEq o] [Nonempty o]

theorem exteriorModular_exp_log (r : FaithfulDensityMatrix n) (c : ℂ) :
    let U := (exteriorEigenbasis r : Matrix n n ℂ)
    NormedSpace.exp (c • matrixLog r.matrix r.posDef)=
      U*Matrix.diagonal (fun j => Complex.exp (c*(Real.log (exteriorEigenvalues r j):ℂ)))*Uᴴ := by
  intro U
  let u := Unitary.toUnits (exteriorEigenbasis r)
  let D := Matrix.diagonal (fun j => (Real.log (exteriorEigenvalues r j):ℂ))
  have h := exteriorEigenbasis_log r
  change matrixLog r.matrix r.posDef=(u:Matrix n n ℂ)*D*(↑u⁻¹:Matrix n n ℂ) at h
  have heq : c • matrixLog r.matrix r.posDef=(u:Matrix n n ℂ)*(c • D)*(↑u⁻¹:Matrix n n ℂ) := by
    conv_lhs => rw [h]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [heq, Matrix.exp_units_conj u (c • D),
      ←Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def, ←Complex.exp_eq_exp_ℂ]
  rfl

theorem exteriorActualModular_Taylor_coord (r : FaithfulDensityMatrix n) (A : Matrix n n ℂ) (t : ℝ) :
    let L := matrixLog r.matrix r.posDef
    let U := (exteriorEigenbasis r : Matrix n n ℂ)
    let B := exteriorBasisEntry r A
    let D := Matrix.diagonal (fun k => (Real.sqrt (exteriorEigenvalues r k):ℂ))
    let C := Matrix.of (fun j k => (Complex.exp (Complex.I*(((-t)*exteriorFrequency r j k):ℂ))-
                              1-Complex.I*(((-t)*exteriorFrequency r j k):ℂ))*B j k)
    ((heisenbergTime L A (-t)-A)+(t*Complex.I) • (L*A-A*L))*CFC.sqrt r.matrix=U*(C*D)*Uᴴ := by
  intro L U B D C
  let l (j : n) := Real.log (exteriorEigenvalues r j)
  let F := Matrix.diagonal (fun j => (l j:ℂ))
  let P := Matrix.diagonal (fun j => Complex.exp ((Complex.I*((-t:ℝ):ℂ))*(l j:ℂ)))
  let R := Matrix.diagonal (fun j => Complex.exp ((-Complex.I*((-t:ℝ):ℂ))*(l j:ℂ)))
  have hi : Uᴴ*U=1 := Unitary.coe_star_mul_self (exteriorEigenbasis r)
  have hA : A=U*B*Uᴴ := (exteriorBasis_restore r A).symm
  have hL : L=U*F*Uᴴ := exteriorEigenbasis_log r
  have hY : CFC.sqrt r.matrix=U*D*Uᴴ := exteriorEigenbasis_sqrt r
  have hH : heisenbergTime L A (-t)=U*(P*B*R)*Uᴴ := by
    change NormedSpace.exp ((Complex.I*((-t:ℝ):ℂ)) • matrixLog r.matrix r.posDef)*A*
      NormedSpace.exp ((-Complex.I*((-t:ℝ):ℂ)) • matrixLog r.matrix r.posDef)=_
    rw [exteriorModular_exp_log,exteriorModular_exp_log,hA]
    change (U*P*Uᴴ)*(U*B*Uᴴ)*(U*R*Uᴴ)=_
    rw [show (U*P*Uᴴ)*(U*B*Uᴴ)*(U*R*Uᴴ)=U*(P*(Uᴴ*U)*B*(Uᴴ*U)*R)*Uᴴ by noncomm_ring,
      hi,mul_one,mul_one]
  have hC : C=(P*B*R-B)+(t*Complex.I) • (F*B-B*F) := by
    ext j k
    simp only [C,F,P,R,l,Matrix.of_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sub_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,exteriorFrequency]
    rw [mul_right_comm,←Complex.exp_add]
    push_cast
    have hE : Complex.I * (-(t:ℂ) * ((Real.log (exteriorEigenvalues r j):ℂ)-(Real.log (exteriorEigenvalues r k):ℂ))) =
      Complex.I * (-(t:ℂ))*(Real.log (exteriorEigenvalues r j):ℂ) +
      -Complex.I * (-(t:ℂ))*(Real.log (exteriorEigenvalues r k):ℂ) := by ring
    rw [hE]
    ring
  rw [hC,hH,hA,hL,hY]
  suffices H :
      let E := (P*B*R-B)+(t*Complex.I) • (F*B-B*F)
      ((U*(P*B*R)*Uᴴ-U*B*Uᴴ)+(t*Complex.I) • ((U*F*Uᴴ)*(U*B*Uᴴ)-(U*B*Uᴴ)*(U*F*Uᴴ)))*(U*D*Uᴴ)
      =U*(E*D)*Uᴴ by exact H
  have hb (X Y : Matrix n n ℂ) : (U*X*Uᴴ)*(U*Y*Uᴴ)=U*(X*Y)*Uᴴ := by
    rw [show (U*X*Uᴴ)*(U*Y*Uᴴ)=U*(X*(Uᴴ*U)*Y)*Uᴴ by noncomm_ring,hi,mul_one]
  intro E
  rw [hb F B,hb B F]
  rw [←Matrix.sub_mul,←Matrix.mul_sub,←Matrix.sub_mul,←Matrix.mul_sub]
  have hs (s : ℂ) (X : Matrix n n ℂ) : s • (U*X*Uᴴ)=U*(s • X)*Uᴴ := by
    rw [Matrix.mul_smul,Matrix.smul_mul]
  rw [hs,←Matrix.add_mul,←Matrix.mul_add,hb]

theorem exteriorMixture_modular_Taylor
    (ρ : FaithfulDensityMatrix (i×o)) {δ : ℝ} (hd : 0<δ) (hd₁ : δ≤1)
    (X : Matrix i i ℂ) (hX : ‖X‖≤1) (t : ℝ) :
    let r := exteriorMixture ρ δ hd hd₁
    let L := matrixLog r.matrix r.posDef
    let A := physicalIdleEmbedding (m:=o) X
    cutHSNorm (((heisenbergTime L A (-t)-A)+(t*Complex.I) • (L*A-A*L))*CFC.sqrt r.matrix)≤
      t^2*(2*Real.sqrt (16*(Real.log (2+(Fintype.card i:ℝ)^2/δ))^4+384)) := by
  intro r L A
  let M := 16*(Real.log (2+(Fintype.card i:ℝ)^2/δ))^4+384
  have hM : 0≤M := by positivity
  rw [exteriorActualModular_Taylor_coord,cutHSNorm_unitary_conjugation (exteriorEigenbasis r)]
  have h := modular_diagonal_Taylor (exteriorEigenvalues r)
    (fun k => (exteriorEigenvalues_pos r k).le) (exteriorFrequency r) (exteriorBasisEntry r A) (-t)
  push_cast at h
  have hR : ∑j,∑k,exteriorEigenvalues r k*‖exteriorBasisEntry r A j k‖^2*(exteriorFrequency r j k)^4≤M :=
    exteriorMixture_modular_fourth_moment ρ hd hd₁ X hX
  apply (sq_le_sq₀ (cutHSNorm_nonneg _) (by positivity)).mp
  refine h.trans ((mul_le_mul_of_nonneg_left hR (by positivity)).trans_eq ?_)
  change 4*(-t)^4*M=(t^2*(2*Real.sqrt M))^2
  rw [mul_pow,mul_pow,Real.sq_sqrt hM]
  ring

end TFIMCKG
