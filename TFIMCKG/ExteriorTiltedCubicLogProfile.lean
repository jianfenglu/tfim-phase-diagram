module
public import TFIMCKG.ExteriorTiltedCubicClockRates
public import TFIMCKG.ExteriorTiltedCubicScreenRate

/-! Simultaneous choice of the actual integer logarithmic collar, once
for all finite volumes and all τ∈[0,1]. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter Asymptotics
open scoped Matrix Matrix.Norms.L2Operator

theorem exterior_tilt_cubic_log_profile (A M P β : ℝ)
    (hA : 0<A) (hM : 0≤M) (hP : 0≤P) (hβ : 0<β) (hPay : 2≤β*A) :
    ∃ R₀ : ℕ,∀R≥R₀,
    let ℓ := exteriorTiltLogRadius A (R:ℝ)
    80≤R ∧ 6≤ℓ ∧ 16*(ℓ+1)≤R ∧
      (R:ℝ)^2*Real.exp (-β*Real.sqrt (Real.sqrt (ℓ:ℝ)))≤1 ∧
      P*Real.exp (-β*Real.sqrt (Real.sqrt (ℓ:ℝ)))≤1 ∧
      ∀τ∈Icc (0:ℝ) 1,
        let v := (10*(2*(ℓ+1)+1)^2:ℕ)*((3*M)*(τ/(exteriorTiltSlabCount R (2*(ℓ+1)):ℝ)))
        0≤v ∧ v≤1/2 ∧ exteriorTiltReinstatementCost*v≤1/2 := by
  obtain ⟨R₁,hG⟩ := exterior_tilted_log_clock_nat_geometry A
  have hSmall := exterior_tilt_cubic_mesh_eventually_small A M (1+exteriorTiltReinstatementCost)
    hM (by linarith only [exterior_tilt_reinstatement_cost_nonneg])
  obtain ⟨T,hT⟩ := eventually_atTop.1 hSmall
  let S := max T (max P (Real.exp (2/A)))
  let R₀ := max R₁ ⌈S⌉₊
  refine ⟨R₀,?_⟩
  intro R hR ℓ
  obtain ⟨hR',hG'⟩ := hG R ((le_max_left _ _).trans hR)
  have hG'' : 16*(ℓ+1)≤R := hG'
  have hR₁ : (1:ℝ)≤(R:ℝ) := by exact_mod_cast (show 1≤R by omega)
  have hSR : S≤(R:ℝ) := (Nat.le_ceil S).trans (by exact_mod_cast (le_max_right R₁ ⌈S⌉₊).trans hR)
  have hP' : P≤(R:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hSR)
  have hTR : T≤(R:ℝ) := (le_max_left _ _).trans hSR
  have hL : 2/A≤Real.log (R:ℝ) := by
    rw [←Real.log_exp (2/A)]
    exact Real.log_le_log (Real.exp_pos _)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hSR))
  have hAlog : 2≤A*Real.log (R:ℝ) := by
    have h := (div_le_iff₀ hA).mp hL
    linarith only [h]
  have hℓ₀ : 6≤ℓ := by
    have h := (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hAlog 4).trans
      (Nat.le_ceil ((A*Real.log (R:ℝ))^4))
    have hh : (6:ℝ)≤(ℓ:ℝ) := (by norm_num : (6:ℝ)≤2^4).trans h
    exact_mod_cast hh
  have hTail := exterior_tilt_log_radius_tail A β (R:ℝ) hA.le hβ.le hR₁ hPay
  have hPtail : P*Real.exp (-β*Real.sqrt (Real.sqrt (ℓ:ℝ)))≤1 := by
    apply le_trans _ hTail
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact hP'.trans (by nlinarith only [mul_nonneg (show 0≤(R:ℝ)-1 by linarith only [hR₁]) (Nat.cast_nonneg (α:=ℝ) R)])
  refine ⟨hR',hℓ₀,hG'',hTail,hPtail,?_⟩
  intro τ hτ v
  obtain ⟨hv,hvR⟩ := exterior_tilt_cubic_mesh_deleted_budget M τ hM hτ.1 hτ.2 R ℓ hG''
  have hh := (mul_le_mul_of_nonneg_left hvR
    (show 0≤1+exteriorTiltReinstatementCost by linarith only [exterior_tilt_reinstatement_cost_nonneg])).trans
      (hT (R:ℝ) hTR)
  refine ⟨hv,?_,?_⟩
  · nlinarith only [hh,mul_nonneg exterior_tilt_reinstatement_cost_nonneg hv]
  · nlinarith only [hh,hv]

end TFIMCKG
