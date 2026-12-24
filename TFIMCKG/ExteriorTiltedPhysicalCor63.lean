module
public import TFIMCKG.ExteriorTiltedRegisterGapBridge

/-! Corollary 6.3 for the original finite-volume Gaussian region heat,
with a volume-independent quartic clock and the exact paired observable.
The dimension used in the clock is the physical number of sites. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator
variable {L : ℕ}

def exteriorTiltAbsorptionClock (k : ℝ) (R : ℕ) : ℝ :=
  Real.exp (8*(k+1)*(1+(R:ℝ))^4)

private theorem tilt_sqrt_exp (x : ℝ) : Real.sqrt (Real.exp x)=Real.exp (x/2) := by
  rw [Real.sqrt_eq_rpow,←Real.exp_mul]
  congr 1
  ring

private theorem tilt_root4_exp (x : ℝ) : Real.sqrt (Real.sqrt (Real.exp x))=Real.exp (x/4) := by
  rw [tilt_sqrt_exp,tilt_sqrt_exp]
  congr 1
  ring

private theorem tilt_root8_exp (x : ℝ) : Real.sqrt (Real.sqrt (Real.sqrt (Real.exp x)))=Real.exp (x/8) := by
  rw [tilt_sqrt_exp,tilt_root4_exp]
  congr 1
  ring

set_option maxHeartbeats 1300000 in
theorem exterior_tilted_cor63_physical
    (b : Boundary) (i : Site L) (K g k : ℝ) (hk : 0≤k) (hHeat : exteriorThermalHeatRate K g≤k)
    (R : ℕ) (A : ExteriorLROp (Site L)) (hA : ‖A‖≤1) (a : ℝ) (ha : 0≤a) :
    let B := spinLightConeBall b i R
    let hQ := hamiltonian_isHermitian L b K g
    let P := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L B)
      (exteriorTiltAbsorptionClock k R)
    (∀ F : ExteriorTiltPhysicalField b i R,
      ‖A (gaussianVectorizeEquiv _ (gibbsSqrt
        (hamiltonian L b K g+F.val) (hQ.add F.property.1)))‖≤a) →
    ‖A*P‖≤2*a+8*Real.exp (1/2:ℝ)*Real.exp (-(R:ℝ)/4) := by
  intro B hQ P hTilt
  let η := Real.exp (-(R:ℝ))
  let t := exteriorTiltAbsorptionClock k R
  let q := (1+(R:ℝ))^4
  let C := Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)
  let M := 1/(2*Real.exp 1*t)
  have hη : 0<η := Real.exp_pos _
  have hη1 : η≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have ht : 0<t := Real.exp_pos _
  have h := exterior_tilted_physical_heat_original L B b K g A hA a η t ha hη hη1 ht
    (fun F hF hFS=>hTilt ⟨F,hF,hFS⟩)
  have hC : C≤Real.exp (k*q) := by
    have hVar : exteriorVarFinalConstant K g≤k/50 := by
      have hh := (le_max_left (exteriorVarFinalConstant K g) (exteriorClockLocalExponent K g)).trans
        (le_max_right 0 (max (exteriorVarFinalConstant K g) (exteriorClockLocalExponent K g)))
      unfold exteriorThermalHeatRate at hHeat
      linarith only [hh,hHeat]
    have hN : (B.card:ℝ)≤(2*(R:ℝ)+1)^2 := by
      exact_mod_cast card_spinLightConeBall_le_square b i R
    have hClk : exteriorClockSize B.card η=1+(B.card:ℝ)+(R:ℝ) := by
      unfold exteriorClockSize η
      rw [one_div,←Real.exp_neg,neg_neg,Real.log_exp]
    have hh : exteriorClockSize B.card η≤6*(1+(R:ℝ))^2 := by rw [hClk]; nlinarith only [hN,Nat.cast_nonneg (α:=ℝ) R]
    have hh₀ : 0≤exteriorClockSize B.card η := by rw [hClk]; positivity
    unfold C
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (k/50)*(exteriorClockSize B.card η)^2 := mul_le_mul_of_nonneg_right hVar (sq_nonneg _)
      _ ≤ (k/50)*(6*(1+(R:ℝ))^2)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh₀ hh 2) (by positivity)
      _ ≤ k*q := by unfold q; nlinarith only [mul_nonneg hk (pow_nonneg (show 0≤1+(R:ℝ) by positivity) 4)]
  have h₂ : (2:ℝ)≤Real.exp 2 := by linarith only [Real.add_one_le_exp 2]
  have h₁₄ : Real.sqrt (Real.sqrt (2*η))≤Real.exp (1/2-(R:ℝ)/4) := by
    calc
      _ ≤ Real.sqrt (Real.sqrt (Real.exp 2*η)) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right h₂ hη.le))
      _ = _ := by
        unfold η
        rw [←Real.exp_add,tilt_root4_exp]
        congr 1
        ring
  have h₂₄ : Real.sqrt (Real.sqrt (2*C))≤Real.exp (1/2+k*q/4) := by
    calc
      _ ≤ Real.sqrt (Real.sqrt (Real.exp 2*Real.exp (k*q))) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
        (mul_le_mul h₂ hC (Real.exp_pos _).le (Real.exp_pos _).le))
      _ = _ := by rw [←Real.exp_add,tilt_root4_exp]; congr 1; ring
  have hM : M≤Real.exp (-(8*(k+1)*q)) := by
    unfold M t exteriorTiltAbsorptionClock
    rw [Real.exp_neg,one_div]
    apply inv_anti₀ (Real.exp_pos _)
    have he : (1:ℝ)≤2*Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    exact le_mul_of_one_le_left (Real.exp_pos _).le he
  have h₈ : Real.sqrt (Real.sqrt (Real.sqrt M))≤Real.exp (-(k+1)*q) := by
    apply (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hM))).trans_eq
    rw [tilt_root8_exp]
    congr 1
    ring
  have h₄ : Real.sqrt (Real.sqrt (2*C))*Real.sqrt (Real.sqrt (Real.sqrt M))≤
      Real.exp (1/2-(R:ℝ)/4) := by
    apply (mul_le_mul h₂₄ h₈ (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hq : (R:ℝ)/4≤q := by
      have hh : 1+(R:ℝ)≤(1+(R:ℝ))^4 := by
        simpa using pow_le_pow_right₀ (show 1≤1+(R:ℝ) by linarith only [Nat.cast_nonneg (α:=ℝ) R])
          (show 1≤(4:ℕ) by norm_num)
      unfold q
      linarith only [hh,Nat.cast_nonneg (α:=ℝ) R]
    nlinarith only [hq,mul_nonneg hk (show 0≤q by unfold q; positivity)]
  change ‖A.comp P‖≤_
  apply h.trans
  have hExp : Real.exp (1/2-(R:ℝ)/4)=Real.exp (1/2:ℝ)*Real.exp (-(R:ℝ)/4) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [hExp] at h₁₄ h₄
  linarith only [h₁₄,h₄]

end TFIMCKG
