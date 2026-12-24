module
public import TFIMCKG.QuantumPinchTensorization
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Algebra.Group.Pi.Units
/-! A trace-preserving rational step tangent to a single physical monomial
Lindblad jump.  All three Kraus matrices are monomial.  The no-jump Kraus
matrix is strictly positive on every input, so a faithful state remains
faithful at every nonnegative step size. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Matrix BigOperators ComplexOrder Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

def monoLoss (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => ((‖v i‖^2 : ℝ):ℂ))

def monoEulerM (v : n → ℂ) (t : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => (((1+t*‖v i‖^2)⁻¹ : ℝ):ℂ))

omit [Fintype n] in
private theorem monoLoss_star (v : n → ℂ) : (monoLoss v)ᴴ=monoLoss v := by
  simp [monoLoss,Matrix.diagonal_conjTranspose]

omit [Fintype n] in
private theorem monoEulerM_star (v : n → ℂ) (t : ℝ) : (monoEulerM v t)ᴴ=monoEulerM v t := by
  simp [monoEulerM,Matrix.diagonal_conjTranspose]

theorem monoLoss_eq (p : n → n) (hp : Function.Involutive p) (v : n → ℂ) :
    (classicalMonomial p v)ᴴ*classicalMonomial p v=monoLoss v := by
  rw [classicalMonomial_loss p hp,monoLoss]
  congr 1; funext i
  rw [Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]

def monoEulerKraus (p : n → n) (v : n → ℂ) (t : ℝ) : Fin 3 → Matrix n n ℂ :=
  ![monoEulerM v t, Real.sqrt (2*t) • (classicalMonomial p v*monoEulerM v t),
    t • (monoLoss v*monoEulerM v t)]

theorem monoEuler_normalized (p : n → n) (hp : Function.Involutive p) (v : n → ℂ)
    (t : ℝ) (ht : 0≤t) : ∑ i, (monoEulerKraus p v t i)ᴴ*monoEulerKraus p v t i=1 := by
  let M := monoEulerM v t
  let D := monoLoss v
  let J := classicalMonomial p v
  have hJ : Jᴴ*J=D := monoLoss_eq p hp v
  have hD : Dᴴ=D := monoLoss_star v
  have hM : Mᴴ=M := monoEulerM_star v t
  rw [Fin.sum_univ_three]
  change Mᴴ*M+(Real.sqrt (2*t) • (J*M))ᴴ*(Real.sqrt (2*t) • (J*M))+
    (t • (D*M))ᴴ*(t • (D*M))=1
  simp only [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_mul,hM,hD,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt (by positivity : 0≤2*t)]
  have he : M*Jᴴ*(J*M) = M*D*M := by rw [←mul_assoc (M*Jᴴ),mul_assoc M Jᴴ J,hJ]
  rw [he]
  change monoEulerM v t*monoEulerM v t + _ • (monoEulerM v t*monoLoss v*monoEulerM v t) +
    _ • (monoEulerM v t*monoLoss v*(monoLoss v*monoEulerM v t)) = 1
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [monoEulerM,monoLoss,Matrix.diagonal_mul_diagonal,Matrix.add_apply,Matrix.smul_apply,
      Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Complex.real_smul]
    have h : 0 < 1+t*‖v i‖^2 := by positivity
    norm_cast
    field_simp [h.ne']; ring
  · simp [monoEulerM,monoLoss,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]

def monoEulerRaw (p : n → n) (v : n → ℂ) (t : ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  let M := monoEulerM v t
  let D := monoLoss v
  let J := classicalMonomial p v
  let B := M*A*M
  B+(2*t) • (J*B*Jᴴ)+t^2 • (D*B*D)

theorem monoEulerRaw_eq_kraus (p : n → n) (v : n → ℂ) (t : ℝ) (ht : 0≤t) (A : Matrix n n ℂ) :
    monoEulerRaw p v t A=entropyKrausOutput (monoEulerKraus p v t) A := by
  let M:=monoEulerM v t
  let J:=classicalMonomial p v
  let D:=monoLoss v
  have hD : Dᴴ=D := monoLoss_star v
  have hM : Mᴴ=M := monoEulerM_star v t
  rw [entropyKrausOutput,Fin.sum_univ_three]
  change _ = M*A*Mᴴ+((Real.sqrt (2*t) • (J*M))*A)*(Real.sqrt (2*t) • (J*M))ᴴ+
    ((t • (D*M))*A)*(t • (D*M))ᴴ
  change M*A*M+(2*t) • (J*(M*A*M)*Jᴴ)+t^2 • (D*(M*A*M)*D) = _
  simp only [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_mul,hD,hM,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Real.mul_self_sqrt (by positivity : 0≤2*t),pow_two,mul_assoc]

private theorem monoEulerM_isUnit (v : n → ℂ) {t : ℝ} (ht : 0≤t) : IsUnit (monoEulerM v t) := by
  apply Matrix.isUnit_diagonal.mpr
  apply Pi.isUnit_iff.mpr
  intro i
  apply isUnit_iff_ne_zero.mpr
  exact_mod_cast inv_ne_zero (by positivity : 1+t*‖v i‖^2≠0)

theorem monoEuler_posDef (p : n → n) (v : n → ℂ) (ρ : FaithfulDensityMatrix n)
    (t : ℝ) (ht : 0≤t) : (monoEulerRaw p v t ρ.matrix).PosDef := by
  rw [monoEulerRaw_eq_kraus p v t ht,entropyKrausOutput,Fin.sum_univ_three]
  apply Matrix.PosDef.add_posSemidef _ (ρ.posDef.posSemidef.mul_mul_conjTranspose_same _)
  apply Matrix.PosDef.add_posSemidef _ (ρ.posDef.posSemidef.mul_mul_conjTranspose_same _)
  exact ρ.posDef.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit (monoEulerM_isUnit v ht))

private theorem kraus_output_trace {ι : Type*} [Fintype ι] (G : ι → Matrix n n ℂ)
    (hG : ∑ i, (G i)ᴴ*G i=1) (A : Matrix n n ℂ) : (entropyKrausOutput G A).trace=A.trace := by
  simp only [entropyKrausOutput,Matrix.trace_sum]
  calc
    _ = ∑ i, (A*((G i)ᴴ*G i)).trace := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc,Matrix.trace_mul_comm (G i),mul_assoc]
    _ = _ := by rw [←Matrix.trace_sum,←Finset.mul_sum,hG,mul_one]

def monoEulerState (p : n → n) (hp : Function.Involutive p) (v : n → ℂ)
    (ρ : FaithfulDensityMatrix n) (t : ℝ) : FaithfulDensityMatrix n :=
  if ht : 0≤t then
    ⟨monoEulerRaw p v t ρ.matrix,monoEuler_posDef p v ρ t ht,by
      rw [monoEulerRaw_eq_kraus p v t ht,kraus_output_trace _ (monoEuler_normalized p hp v t ht),ρ.trace_one]⟩
  else ρ

theorem monoEulerState_matrix (p : n → n) (hp : Function.Involutive p) (v : n → ℂ)
    (ρ : FaithfulDensityMatrix n) (t : ℝ) (ht : 0≤t) :
    (monoEulerState p hp v ρ t).matrix=monoEulerRaw p v t ρ.matrix := by
  simp [monoEulerState,ht]

omit [Fintype n] in
private theorem monoEulerM_zero (v : n → ℂ) : monoEulerM v 0=1 := by simp [monoEulerM]

theorem monoEulerRaw_zero (p : n → n) (v : n → ℂ) (A : Matrix n n ℂ) :
    monoEulerRaw p v 0 A=A := by simp [monoEulerRaw,monoEulerM_zero]

theorem monoEulerState_zero (p : n → n) (hp : Function.Involutive p) (v : n → ℂ)
    (ρ : FaithfulDensityMatrix n) : monoEulerState p hp v ρ 0=ρ :=
  faithfulDensity_eq_of_matrix_eq ((monoEulerState_matrix p hp v ρ 0 le_rfl).trans (monoEulerRaw_zero _ _ _))

def monoEulerVelocity (p : n → n) (v : n → ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (2:ℝ) • (classicalMonomial p v*A*(classicalMonomial p v)ᴴ) -
    monoLoss v*A-A*monoLoss v

private theorem monoEulerM_deriv (v : n → ℂ) :
    HasDerivAt (monoEulerM v) (-monoLoss v) 0 := by
  let F : (n → ℂ) →L[ℝ] Matrix n n ℂ := (Matrix.diagonalLinearMap n ℝ ℂ).toContinuousLinearMap
  have h : HasDerivAt (fun t : ℝ => fun i : n => (((1+t*‖v i‖^2)⁻¹:ℝ):ℂ))
        (fun i : n => ((-‖v i‖^2:ℝ):ℂ)) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply HasDerivAt.ofReal_comp
    have hz := ((((hasDerivAt_id (0:ℝ)).mul_const (‖v i‖^2)).const_add 1).inv (by norm_num))
    simpa [Pi.inv_def] using! hz
  have hh := F.hasFDerivAt.comp_hasDerivAt 0 h
  convert hh using 1
  · rfl
  change -Matrix.diagonal _=Matrix.diagonal _
  simp [Matrix.diagonal_neg,Complex.ofReal_neg]

theorem monoEulerState_deriv (p : n → n) (hp : Function.Involutive p) (v : n → ℂ)
    (ρ : FaithfulDensityMatrix n) :
    HasDerivWithinAt (fun t => (monoEulerState p hp v ρ t).matrix)
      (monoEulerVelocity p v ρ.matrix) (Ici 0) 0 := by
  let M:=monoEulerM v
  let D:=monoLoss v
  let J:=classicalMonomial p v
  let B (t : ℝ) := M t*ρ.matrix*M t
  have hM := monoEulerM_deriv v
  have hB : HasDerivAt B (-D*ρ.matrix-ρ.matrix*D) 0 := by
    simpa [Pi.mul_def,B,M,D,monoEulerM_zero,sub_eq_add_neg] using! (hM.mul_const ρ.matrix).mul hM
  have hX := ((hasDerivAt_id (0:ℝ)).const_mul 2).smul ((hB.const_mul J).mul_const Jᴴ)
  have hY := ((hasDerivAt_id (0:ℝ)).pow 2).smul ((hB.const_mul D).mul_const D)
  have h := (hB.add hX).add hY
  have h' : HasDerivAt (fun t => monoEulerRaw p v t ρ.matrix) (monoEulerVelocity p v ρ.matrix) 0 := by
    convert h using 1
    · rfl
    · simp [monoEulerVelocity,B,M,J,D,Pi.pow_apply,monoEulerM_zero]
      abel
  apply h'.hasDerivWithinAt.congr_of_mem
  · exact fun t ht => monoEulerState_matrix p hp v ρ t ht
  · exact le_rfl
end TFIMCKG

