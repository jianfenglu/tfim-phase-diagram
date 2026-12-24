module
public import TFIMCKG.ExteriorRegionalStripPower
public import TFIMCKG.ExteriorDoubledHeatKraus
public import TFIMCKG.FaithfulRegionalEvolution
import all TFIMCKG.TraceMixing

/-! Exact unnormalized Gibbs half and quarter similarities for the
original finite-time Gaussian channel. Partition constants cancel
on the operator maps, not on arbitrary input densities. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

def regionalStateGenerator {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) : Matrix n n ℂ→L[ℂ]Matrix n n ℂ :=
  (gaussianGeneratorLinearMap hQ p).toContinuousLinearMap

def regionalObsGenerator {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) : Matrix n n ℂ→L[ℂ]Matrix n n ℂ :=
  (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap

def regionalStateExp {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ→L[ℂ]Matrix n n ℂ :=
  NormedSpace.exp (t • regionalStateGenerator hQ p)

def regionalObsExp {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ→L[ℂ]Matrix n n ℂ :=
  NormedSpace.exp (t • regionalObsGenerator hQ p)

def regionalDoubleExp {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ→L[ℂ]Matrix n n ℂ :=
  NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p)

def regionalExpo (Q : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (z • Q)

theorem exterior_regional_expo_add (Q : Matrix n n ℂ) (a b : ℂ) :
    regionalExpo Q a*regionalExpo Q b=regionalExpo Q (a+b) :=
  (exterior_exp_smul_add Q a b).symm

theorem exterior_regional_state_eq {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) :
    regionalStateExp hQ p t X=gaussianStateEvolution hQ p t X :=
  (gaussianStateEvolution_eq_physical_exp hQ p t X).symm

private theorem exterior_regional_gibbsSqrt_expo {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) :
    gibbsSqrt Q hQ=(((Real.sqrt (partitionFunction Q))⁻¹:ℝ):ℂ) • regionalExpo Q (-1/2) := by
  unfold gibbsSqrt gibbsWeight regionalExpo
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),←neg_smul]
  norm_num

private theorem exterior_regional_gibbsFourth_expo {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) :
    gibbsFourthRoot Q hQ=(((Real.sqrt (Real.sqrt (partitionFunction Q)))⁻¹:ℝ):ℂ) • regionalExpo Q (-1/4) := by
  unfold gibbsFourthRoot gibbsWeight regionalExpo
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),←neg_smul]
  norm_num

private theorem exterior_regional_half_intertwine {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (X : Matrix n n ℂ) :
    let U := regionalExpo Q (-1/2)
    regionalStateGenerator hQ p (U*X*U)=U*regionalObsGenerator hQ p X*U := by
  intro U
  let c : ℂ := ((Real.sqrt (partitionFunction Q))⁻¹:ℝ)
  have hc : c≠0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.2 (partitionFunction_pos Q hQ)).ne')
  have h := gaussianGenerator_gibbs_intertwining hQ p hp X
  change gaussianGenerator hQ p (gibbsSqrt Q hQ*X*gibbsSqrt Q hQ) =
    gibbsSqrt Q hQ*gaussianHeisenberg hQ p X*gibbsSqrt Q hQ at h
  rw [exterior_regional_gibbsSqrt_expo hQ] at h
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,gaussianGenerator_smul] at h
  change gaussianGenerator hQ p (U*X*U)=U*gaussianHeisenbergLinearMap hQ p X*U
  rw [gaussianHeisenbergLinearMap_apply hQ p hp]
  exact smul_right_injective _ (mul_ne_zero hc hc) h

private theorem exterior_regional_quarter_intertwine {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (X : Matrix n n ℂ) :
    let V := regionalExpo Q (-1/4)
    exteriorDoubledHeatGenerator hQ p (V*X*V)=V*regionalObsGenerator hQ p X*V := by
  intro V
  let c : ℂ := ((Real.sqrt (Real.sqrt (partitionFunction Q)))⁻¹:ℝ)
  have hc : c≠0 := Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (Real.sqrt_pos.2 (Real.sqrt_pos.2 (partitionFunction_pos Q hQ))).ne')
  have h := gaussianDoubledGenerator_kmsSandwich hQ p hp X
  unfold kmsSandwich at h
  rw [exterior_regional_gibbsFourth_expo hQ] at h
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,map_smul] at h
  change gaussianDoubledGenerator hQ p (V*X*V)=V*gaussianHeisenbergLinearMap hQ p X*V
  rw [gaussianHeisenbergLinearMap_apply hQ p hp]
  exact smul_right_injective _ (mul_ne_zero hc hc) h

theorem exterior_regional_state_half_intertwine {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (t : ℝ) (X : Matrix n n ℂ) :
    let U := regionalExpo Q (-1/2)
    regionalStateExp hQ p t (U*X*U)=U*regionalObsExp hQ p t X*U := by
  intro U
  let J := (LinearMap.mulLeftRight ℂ (U,U)).toContinuousLinearMap
  have h (A : Matrix n n ℂ) : J ((t • regionalObsGenerator hQ p) A) =
      (t • regionalStateGenerator hQ p) (J A) := by
    change J ((t:ℂ) • (regionalObsGenerator hQ p A)) =
      (t:ℂ) • regionalStateGenerator hQ p (J A)
    rw [map_smul]
    exact congrArg ((t:ℂ) • ·) (exterior_regional_half_intertwine hQ p hp A).symm
  exact (endExp_intertwine _ _ J h X).symm

theorem exterior_regional_double_quarter_intertwine {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (t : ℝ) (X : Matrix n n ℂ) :
    let V := regionalExpo Q (-1/4)
    regionalDoubleExp hQ p t (V*X*V)=V*regionalObsExp hQ p t X*V := by
  intro V
  let J := (LinearMap.mulLeftRight ℂ (V,V)).toContinuousLinearMap
  have h (A : Matrix n n ℂ) : J ((t • regionalObsGenerator hQ p) A) =
      (t • exteriorDoubledHeatGenerator hQ p) (J A) := by
    change J ((t:ℂ) • (regionalObsGenerator hQ p A)) =
      (t:ℂ) • exteriorDoubledHeatGenerator hQ p (J A)
    rw [map_smul]
    exact congrArg ((t:ℂ) • ·) (exterior_regional_quarter_intertwine hQ p hp A).symm
  exact (endExp_intertwine _ _ J h X).symm

theorem exterior_regional_double_from_state {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (t : ℝ) (Y : Matrix n n ℂ) :
    let V := regionalExpo Q (-1/4)
    let P := regionalExpo Q (1/4)
    P*regionalStateExp hQ p t (V*Y*V)*P=regionalDoubleExp hQ p t Y := by
  intro V P
  let U := regionalExpo Q (-1/2)
  let X := P*Y*P
  have hVP : V*P=1 := by unfold V P; rw [exterior_regional_expo_add,show (-1/4:ℂ)+1/4=0 by ring]; simp [regionalExpo]
  have hPV : P*V=1 := by unfold V P; rw [exterior_regional_expo_add,show (1/4:ℂ)+(-1/4)=0 by ring]; simp [regionalExpo]
  have hPU : P*U=V := by unfold P U V; rw [exterior_regional_expo_add]; congr 1; ring
  have hUP : U*P=V := by unfold P U V; rw [exterior_regional_expo_add]; congr 1; ring
  have hX : V*X*V=Y := by
    unfold X
    rw [show V*(P*Y*P)*V=(V*P)*Y*(P*V) by noncomm_ring,hVP,hPV,one_mul,mul_one]
  have hY : U*X*U=V*Y*V := by
    unfold X
    rw [show U*(P*Y*P)*U=(U*P)*Y*(P*U) by noncomm_ring,hUP,hPU]
  have hT := exterior_regional_state_half_intertwine hQ p hp t X
  change regionalStateExp hQ p t (U*X*U)=U*regionalObsExp hQ p t X*U at hT
  have hH := exterior_regional_double_quarter_intertwine hQ p hp t X
  change regionalDoubleExp hQ p t (V*X*V)=V*regionalObsExp hQ p t X*V at hH
  rw [hX] at hH
  rw [←hY,hT,hH]
  rw [show P*(U*regionalObsExp hQ p t X*U)*P=(P*U)*regionalObsExp hQ p t X*(U*P) by noncomm_ring,
    hPU,hUP]

end TFIMCKG
