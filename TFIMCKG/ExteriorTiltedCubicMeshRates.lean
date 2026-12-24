module
public import TFIMCKG.ExteriorTiltedCubicSlabFields
public import TFIMCKG.ExteriorTiltedClockScalarAsymptotic
public import TFIMCKG.ExteriorTiltedPhysicalSlabMesh
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The concrete planar mesh pays the real cubic deleted norm with
h(1+ℓ)^2 and no volume term. Its exact positive exponent is a fourth
power of the collar width, hence log^16 rather than R^ε. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter Asymptotics
open scoped BigOperators Matrix Matrix.Norms.L2Operator

theorem exterior_tilt_cubic_mesh_deleted_budget
    (M τ : ℝ) (hM : 0≤M) (hτ : 0≤τ) (hτ₁ : τ≤1) (R ℓ : ℕ)
    (hR : 16*(ℓ+1)≤R) :
    let W := 2*(ℓ+1)
    let h := τ/(exteriorTiltSlabCount R W:ℝ)
    let v := (10*(2*(ℓ+1)+1)^2:ℕ)*((3*M)*h)
    0≤v ∧ v≤2160*M*((ℓ:ℝ)+1)^3/(R:ℝ) := by
  intro W h v
  have hW : 0<W := by dsimp [W]; omega
  have hRw : 4*W≤R := by dsimp [W]; omega
  obtain ⟨_,hh,_,hhR⟩ := exterior_tilt_mesh_time R W hW hRw τ hτ
  have hRp : (0:ℝ)<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have hℓ : (1:ℝ)≤(ℓ:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) ℓ]
  have hH : h≤8*((ℓ:ℝ)+1)/(R:ℝ) := by
    apply hhR.trans
    unfold W
    push_cast
    apply div_le_div_of_nonneg_right _ hRp.le
    nlinarith only [mul_le_mul_of_nonneg_left hτ₁ (show 0≤8*((ℓ:ℝ)+1) by positivity)]
  have hSq : (2*((ℓ:ℝ)+1)+1)^2≤9*((ℓ:ℝ)+1)^2 := by
    have hh : 2*((ℓ:ℝ)+1)+1≤3*((ℓ:ℝ)+1) := by linarith
    convert pow_le_pow_left₀ (by positivity : 0≤2*((ℓ:ℝ)+1)+1) hh 2 using 1
    ring
  refine ⟨by unfold v; positivity,?_⟩
  unfold v
  push_cast
  calc
    _ ≤ (10*(9*((ℓ:ℝ)+1)^2))*((3*M)*(8*((ℓ:ℝ)+1)/(R:ℝ))) := by gcongr
    _ = _ := by ring

theorem exterior_tilt_cubic_mesh_rates
    (R ρ ℓ : ℕ) (hρ : ρ≤R) (hR : 16*(ℓ+1)≤R)
    (τ M E₀ E₁ γ : ℝ) (hτ : 0≤τ) (hτ₁ : τ≤1)
    (hM : 0≤M) (hE₀ : 0≤E₀) (hE₁ : 0≤E₁) (hγ : 0≤γ)
    (hTail : (R:ℝ)^2*Real.exp (-γ*Real.sqrt (Real.sqrt (ℓ:ℝ)))≤1) :
    let W := 2*(ℓ+1)
    let h := τ/(exteriorTiltSlabCount R W:ℝ)
    let v := (10*(2*(ℓ+1)+1)^2:ℕ)*((3*M)*h)
    let A := E₀*Real.exp (-γ*Real.sqrt (Real.sqrt (ℓ:ℝ)))
    let fee := E₁*v
    20*(ρ:ℝ)*((ρ:ℝ)+1)*A+20*((ℓ:ℝ)+1)*((ρ:ℝ)+1)*fee≤
      40*E₀+86400*E₁*M*((ℓ:ℝ)+1)^4 := by
  intro W h v A fee
  obtain ⟨hv,hVc⟩ := exterior_tilt_cubic_mesh_deleted_budget M τ hM hτ hτ₁ R ℓ hR
  have hR1 : (1:ℝ)≤(R:ℝ) := by exact_mod_cast (show 1≤R by omega)
  have hRpos : (0:ℝ)<(R:ℝ) := by linarith
  have hρR : (ρ:ℝ)≤R := by exact_mod_cast hρ
  have hρR' : (ρ:ℝ)+1≤2*(R:ℝ) := by linarith
  have hA : 0≤A := by unfold A; positivity
  have hfee : 0≤fee := by unfold fee; positivity
  have h1 : 20*(ρ:ℝ)*((ρ:ℝ)+1)*A≤40*E₀ := by
    calc
      _ ≤ 20*(R:ℝ)*(2*(R:ℝ))*A := by gcongr
      _ = 40*E₀*((R:ℝ)^2*Real.exp (-γ*Real.sqrt (Real.sqrt (ℓ:ℝ)))) := by unfold A; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hTail
  have h2 : 20*((ℓ:ℝ)+1)*((ρ:ℝ)+1)*fee≤86400*E₁*M*((ℓ:ℝ)+1)^4 := by
    calc
      _ ≤ 20*((ℓ:ℝ)+1)*(2*(R:ℝ))*(E₁*(2160*M*((ℓ:ℝ)+1)^3/(R:ℝ))) := by unfold fee; gcongr
      _ = _ := by field_simp [hRpos.ne']; ring
  exact add_le_add h1 h2

theorem exterior_tilt_cubic_mesh_eventually_small
    (A M κ : ℝ) (hM : 0≤M) (hκ : 0≤κ) :
    ∀ᶠ R : ℝ in atTop,
      κ*(2160*M*((exteriorTiltLogRadius A R:ℝ)+1)^3/R)≤(1/2:ℝ) := by
  let K := κ*(2160*M)*(A^4+2)^3+1
  have hK : 0<K := by unfold K; positivity
  have h := (isLittleO_log_rpow_rpow_atTop (12:ℝ) (show (0:ℝ)<1 by norm_num)).bound
    (show 0<(1/2:ℝ)/K by positivity)
  filter_upwards [h,eventually_ge_atTop (Real.exp 1)] with R h' hR
  have hPos : 0<R := (Real.exp_pos 1).trans_le hR
  have hL : 1≤Real.log R := by
    rw [←Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hR
  have h12 : Real.log R ^ (12:ℝ)=(Real.log R)^12 := Real.rpow_natCast (Real.log R) 12
  have hn : ‖Real.log R ^ (12:ℝ)‖≤(1/2:ℝ)/K*‖R‖ := by simpa only [Real.rpow_one] using h'
  rw [h12,Real.norm_of_nonneg (pow_nonneg (by linarith : 0≤Real.log R) (12:ℕ)),
    Real.norm_of_nonneg hPos.le] at hn
  have hbound : K*(Real.log R)^12≤(1/2:ℝ)*R := by
    have hp : (Real.log R)^12≤((1/2:ℝ)*R)/K := hn.trans_eq (by ring)
    exact (mul_comm ..).le.trans ((le_div_iff₀ hK).mp hp)
  have h4 : 1≤(Real.log R)^4 := one_le_pow₀ hL
  have hℓ : (exteriorTiltLogRadius A R:ℝ)+1≤(A^4+2)*(Real.log R)^4 := by
    nlinarith only [h4,exterior_tilt_log_radius_upper A R hR]
  rw [←mul_div_assoc,←mul_assoc]
  apply (div_le_iff₀ hPos).mpr
  calc
    _ ≤ κ*(2160*M)*(((A^4+2)*(Real.log R)^4)^3) := by gcongr
    _ = (κ*(2160*M)*(A^4+2)^3)*(Real.log R)^12 := by ring
    _ ≤ K*(Real.log R)^12 := by unfold K; nlinarith only [pow_nonneg (by linarith : 0≤Real.log R) 12]
    _ ≤ _ := hbound

end TFIMCKG
