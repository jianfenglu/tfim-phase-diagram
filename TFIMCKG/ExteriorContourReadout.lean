module
public import TFIMCKG.ExteriorContourSignal
public import TFIMCKG.ExteriorVariationalFlow

/-! Exact real and imaginary clock readouts for the modular mismatch.
The Gaussian frequency truncation and the Fourier multiplier analysis
can communicate through these identities without changing clocks. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

def exteriorHamiltonianUnitary (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (t : ℝ) :
    unitary (Matrix n n ℂ) :=
  ⟨NormedSpace.exp ((Complex.I*(t:ℂ)) • Q),
    Matrix.mem_unitaryGroup_iff'.mpr (heisenbergExp_conjTranspose_mul Q hQ t)⟩

theorem exteriorHamiltonianUnitary_star (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (t : ℝ) :
    (exteriorHamiltonianUnitary Q hQ t:Matrix n n ℂ)ᴴ=NormedSpace.exp ((-Complex.I*(t:ℂ)) • Q) := by
  change (NormedSpace.exp ((Complex.I*(t:ℂ)) • Q))ᴴ=_
  rw [←Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,hQ.eq]
  simp [Complex.star_def]

theorem exteriorContourSignal_defect_norm (Q A : Matrix n n ℂ)
    (r : FaithfulDensityMatrix n) (v : ℝ) :
    let B := NormedSpace.exp ((1/2:ℂ) • Q)*A*NormedSpace.exp ((-1/2:ℂ) • Q)
    cutHSNorm (exteriorContourSignal Q A r v-exteriorContourSignal Q A r ((v:ℂ)-Complex.I/2)) =
      cutHSNorm (heisenbergTime Q A v*CFC.sqrt r.matrix-CFC.sqrt r.matrix*heisenbergTime Q B v) := by
  intro B
  let D := matrixLog r.matrix r.posDef
  let U := exteriorHamiltonianUnitary D (matrixLog_isHermitian _ _) v
  have hL : (U:Matrix n n ℂ)=NormedSpace.exp ((Complex.I*(v:ℂ)) • D) := rfl
  have hR : (U:Matrix n n ℂ)ᴴ=NormedSpace.exp ((-Complex.I*(v:ℂ)) • D) :=
    exteriorHamiltonianUnitary_star D (matrixLog_isHermitian _ _) v
  rw [exteriorContourSignal_real,exteriorContourSignal_half_shift]
  change cutHSNorm ((U:Matrix n n ℂ)*(heisenbergTime Q A v*CFC.sqrt r.matrix)*
      NormedSpace.exp ((-Complex.I*(v:ℂ)) • D) -
      (U:Matrix n n ℂ)*(CFC.sqrt r.matrix*heisenbergTime Q B v)*
      NormedSpace.exp ((-Complex.I*(v:ℂ)) • D))=_
  rw [←hR,←Matrix.sub_mul,←Matrix.mul_sub,cutHSNorm_unitary_conjugation]

theorem exteriorContourSignal_real_increment (Q A : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (r : FaithfulDensityMatrix n) (v t : ℝ) :
    let D := matrixLog r.matrix r.posDef
    let U := exteriorHamiltonianUnitary D (matrixLog_isHermitian _ _) v
    let W := exteriorHamiltonianUnitary D (matrixLog_isHermitian _ _) t *
      exteriorHamiltonianUnitary Q hQ t
    exteriorContourSignal Q A r ((v+t:ℝ):ℂ)-exteriorContourSignal Q A r v =
      (U:Matrix n n ℂ)*(((W:Matrix n n ℂ)*heisenbergTime Q A v*(W:Matrix n n ℂ)ᴴ-
        heisenbergTime Q A v)*CFC.sqrt r.matrix)*(U:Matrix n n ℂ)ᴴ := by
  intro D U W
  let Y := CFC.sqrt r.matrix
  let L := NormedSpace.exp ((Complex.I*(v:ℂ)) • D)
  let R := NormedSpace.exp ((-Complex.I*(v:ℂ)) • D)
  let l := NormedSpace.exp ((Complex.I*(t:ℂ)) • D)
  let rₜ := NormedSpace.exp ((-Complex.I*(t:ℂ)) • D)
  let P := NormedSpace.exp ((Complex.I*(v:ℂ)) • Q)
  let T := NormedSpace.exp ((-Complex.I*(v:ℂ)) • Q)
  let p := NormedSpace.exp ((Complex.I*(t:ℂ)) • Q)
  let q := NormedSpace.exp ((-Complex.I*(t:ℂ)) • Q)
  have hW : (W:Matrix n n ℂ)=l*p := rfl
  have hWc : (W:Matrix n n ℂ)ᴴ=q*rₜ := by
    change ((exteriorHamiltonianUnitary D (matrixLog_isHermitian _ _) t:Matrix n n ℂ)*
      (exteriorHamiltonianUnitary Q hQ t:Matrix n n ℂ))ᴴ=_
    rw [Matrix.conjTranspose_mul,exteriorHamiltonianUnitary_star,exteriorHamiltonianUnitary_star]
  have hUR : (U:Matrix n n ℂ)ᴴ=R := exteriorHamiltonianUnitary_star D (matrixLog_isHermitian _ _) v
  have hl : NormedSpace.exp ((Complex.I*(↑(v+t):ℂ)) • D)=L*l := by
    rw [Complex.ofReal_add,mul_add,exterior_exp_smul_add]
  have hr : NormedSpace.exp ((-Complex.I*(↑(v+t):ℂ)) • D)=rₜ*R := by
    rw [Complex.ofReal_add,mul_add,add_comm,exterior_exp_smul_add]
  have hp : NormedSpace.exp ((Complex.I*(↑(v+t):ℂ)) • Q)=p*P := by
    rw [Complex.ofReal_add,mul_add,add_comm,exterior_exp_smul_add]
  have hq : NormedSpace.exp ((-Complex.I*(↑(v+t):ℂ)) • Q)=T*q := by
    rw [Complex.ofReal_add,mul_add,exterior_exp_smul_add]
  have hRY : (rₜ*R)*Y=Y*(rₜ*R) := by
    exact ((exterior_state_modular_commutes_sqrt r (-Complex.I*(t:ℂ))).mul_right
      (exterior_state_modular_commutes_sqrt r (-Complex.I*(v:ℂ)))).eq.symm
  have hR₀ : R*Y=Y*R := (exterior_state_modular_commutes_sqrt r (-Complex.I*(v:ℂ))).eq.symm
  unfold exteriorContourSignal
  dsimp only
  rw [hl,hr,hp,hq,hWc,hW,hUR]
  change (L*l)*(p*P)*A*(T*q)*(rₜ*R)*Y-L*P*A*T*R*Y =
    L*(((l*p)*(P*A*T)*(q*rₜ)-P*A*T)*Y)*R
  -- Move the individual clock factors past the square root without moving a
  -- physical operator or changing the order of the two Hamiltonian clocks.
  have hRY₀ : (rₜ*R)*Y=(rₜ*Y)*R := by rw [mul_assoc,hR₀,←mul_assoc]
  rw [mul_assoc (L*l*(p*P)*A*(T*q)) (rₜ*R) Y,
    mul_assoc (L*P*A*T) R Y,hRY₀,hR₀]

  noncomm_ring

end TFIMCKG
