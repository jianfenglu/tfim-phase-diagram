module
public import TFIMCKG.ExteriorActualModularTaylor

/-! Exact complex clock signal used in Lemma 4.3.
At the imaginary shift by -i/2 it is precisely the right-ended
imaginary-time gradient, without dropping any Gibbs square root. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.Operator BigOperators MatrixOrder ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exterior_exp_smul_add (Q : Matrix n n ℂ) (a b : ℂ) :
    NormedSpace.exp ((a+b) • Q)=NormedSpace.exp (a • Q)*NormedSpace.exp (b • Q) := by
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl Q).smul_left a).smul_right b)]

theorem exterior_half_log_sqrt (r : FaithfulDensityMatrix n) :
    NormedSpace.exp ((1/2:ℂ) • matrixLog r.matrix r.posDef)=CFC.sqrt r.matrix := by
  rw [exteriorModular_exp_log,exteriorEigenbasis_sqrt]
  congr 1
  congr 1
  have he (j : n) : Complex.exp ((1/2:ℂ) * (Real.log (exteriorEigenvalues r j):ℂ)) =
      (Real.sqrt (exteriorEigenvalues r j):ℂ) := by
    rw [show (1/2:ℂ)*(Real.log (exteriorEigenvalues r j):ℂ)=
        ((Real.log (exteriorEigenvalues r j)/2:ℝ):ℂ) by push_cast;ring,← Complex.ofReal_exp,
      Real.exp_half,Real.exp_log (exteriorEigenvalues_pos r j)]
  simp_rw [he]

theorem exterior_neg_half_log_sqrt (r : FaithfulDensityMatrix n) :
    NormedSpace.exp ((-1/2:ℂ) • matrixLog r.matrix r.posDef)*CFC.sqrt r.matrix=1 := by
  rw [←exterior_half_log_sqrt,←exterior_exp_smul_add]
  convert (NormedSpace.exp_zero : NormedSpace.exp (0:Matrix n n ℂ)=1) using 1
  norm_num

theorem exterior_state_modular_commutes_sqrt (r : FaithfulDensityMatrix n) (a : ℂ) :
    Commute (CFC.sqrt r.matrix) (NormedSpace.exp (a • matrixLog r.matrix r.posDef)) := by
  rw [←exterior_half_log_sqrt]
  exact ((((Commute.refl _).smul_left (1/2:ℂ)).smul_right a).exp_left).exp_right

def exteriorContourSignal (Q A : Matrix n n ℂ) (r : FaithfulDensityMatrix n) (w : ℂ) :
    Matrix n n ℂ :=
  let D := matrixLog r.matrix r.posDef
  NormedSpace.exp ((Complex.I*w) • D)*NormedSpace.exp ((Complex.I*w) • Q)*A*
    NormedSpace.exp ((-Complex.I*w) • Q)*NormedSpace.exp ((-Complex.I*w) • D)*CFC.sqrt r.matrix

theorem exteriorContourSignal_real (Q A : Matrix n n ℂ) (r : FaithfulDensityMatrix n) (v : ℝ) :
    let D := matrixLog r.matrix r.posDef
    let L := NormedSpace.exp ((Complex.I*(v:ℂ)) • D)
    let R := NormedSpace.exp ((-Complex.I*(v:ℂ)) • D)
    exteriorContourSignal Q A r v=L*(heisenbergTime Q A v*CFC.sqrt r.matrix)*R := by
  intro D L R
  have h := (exterior_state_modular_commutes_sqrt r (-Complex.I*(v:ℂ))).eq
  let P := NormedSpace.exp ((Complex.I*(v:ℂ)) • Q)
  let T := NormedSpace.exp ((-Complex.I*(v:ℂ)) • Q)
  change L*P*A*T*R*CFC.sqrt r.matrix=L*(P*A*T*CFC.sqrt r.matrix)*R
  rw [mul_assoc (L*P*A*T),show R*CFC.sqrt r.matrix=CFC.sqrt r.matrix*R from h.symm]
  noncomm_ring

theorem exteriorContourSignal_half_shift (Q A : Matrix n n ℂ) (r : FaithfulDensityMatrix n) (v : ℝ) :
    let D := matrixLog r.matrix r.posDef
    let L := NormedSpace.exp ((Complex.I*(v:ℂ)) • D)
    let R := NormedSpace.exp ((-Complex.I*(v:ℂ)) • D)
    let B := NormedSpace.exp ((1/2:ℂ) • Q)*A*NormedSpace.exp ((-1/2:ℂ) • Q)
    exteriorContourSignal Q A r ((v:ℂ)-Complex.I/2)=L*(CFC.sqrt r.matrix*heisenbergTime Q B v)*R := by
  intro D L R B
  let Y := CFC.sqrt r.matrix
  let E := NormedSpace.exp ((-1/2:ℂ) • D)
  let P := NormedSpace.exp ((Complex.I*(v:ℂ)) • Q)
  let T := NormedSpace.exp ((-Complex.I*(v:ℂ)) • Q)
  let P' := NormedSpace.exp ((1/2:ℂ) • Q)
  let T' := NormedSpace.exp ((-1/2:ℂ) • Q)
  have h₁ : Complex.I*((v:ℂ)-Complex.I/2)=Complex.I*(v:ℂ)+1/2 := by
    rw [mul_sub,←mul_div_assoc,Complex.I_mul_I];ring
  have h₂ : -Complex.I*((v:ℂ)-Complex.I/2)=-Complex.I*(v:ℂ)+(-1/2) := by
    rw [neg_mul,h₁];ring
  have hu : NormedSpace.exp ((Complex.I*(v:ℂ)+1/2) • D)=L*Y := by
    rw [exterior_exp_smul_add]; exact congrArg (fun z=>L*z) (exterior_half_log_sqrt r)
  have hd : NormedSpace.exp ((-Complex.I*(v:ℂ)+(-1/2)) • D)=E*R := by
    rw [add_comm,exterior_exp_smul_add]
  have hp : NormedSpace.exp ((Complex.I*(v:ℂ)+1/2) • Q)=P*P' :=
    exterior_exp_smul_add _ _ _
  have hq : NormedSpace.exp ((-Complex.I*(v:ℂ)+(-1/2)) • Q)=T'*T := by
    rw [add_comm,exterior_exp_smul_add]
  have he : E*Y=1 := exterior_neg_half_log_sqrt r
  have hr : R*Y=Y*R := (exterior_state_modular_commutes_sqrt r (-Complex.I*(v:ℂ))).eq.symm
  have hEY : (E*R)*Y=R := by rw [mul_assoc,hr,←mul_assoc,he,one_mul]
  change (NormedSpace.exp ((Complex.I*((v:ℂ)-Complex.I/2)) • D) *
    NormedSpace.exp ((Complex.I*((v:ℂ)-Complex.I/2)) • Q)*A*
    NormedSpace.exp ((-Complex.I*((v:ℂ)-Complex.I/2)) • Q)*
    NormedSpace.exp ((-Complex.I*((v:ℂ)-Complex.I/2)) • D))*Y=_
  rw [h₁,h₂,hu,hd,hp,hq,mul_assoc _ (E*R) Y,hEY]
  change (L*Y)*(P*P')*A*(T'*T)*R=L*(Y*(P*(P'*A*T')*T))*R
  noncomm_ring

end TFIMCKG
