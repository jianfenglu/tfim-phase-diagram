module
public import TFIMCKG.ExteriorCommonClockIterate

/-! Uniform exponential bounds on the actual dyadic commutator terms. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem exterior_thermal_rate_lower (K g : ℝ) : 4≤exteriorThermalHeatRate K g := by
  unfold exteriorThermalHeatRate
  have h : 0≤max 0 (max (exteriorVarFinalConstant K g) (exteriorClockLocalExponent K g)) := le_max_left ..
  linarith only [mul_nonneg (by norm_num : (0:ℝ)≤50) h]

theorem exterior_thermal_prefactor_nonneg : 0≤exteriorThermalSourcePrefactor := by
  unfold exteriorThermalSourcePrefactor
  positivity

theorem exterior_transport_term_norm_le {A : Type*} [NormedRing A]
    (S : A) (P : ℕ→A) (j : ℕ) (hP : ‖P j‖≤1) :
    ‖purificationTransportTerm S P j‖≤2*‖purificationTransportIterate S P j‖ := by
  let D := purificationTransportIterate S P j
  change ‖D*P j-P j*D‖≤2*‖D‖
  have hL := (norm_mul_le D (P j)).trans
    (mul_le_mul_of_nonneg_left hP (norm_nonneg D))
  have hR := (norm_mul_le (P j) D).trans
    (mul_le_mul_of_nonneg_right hP (norm_nonneg D))
  have h := (norm_sub_le (D*P j) (P j*D)).trans (add_le_add hL hR)
  simpa only [mul_one,one_mul,two_mul] using h

theorem exterior_dyadic_radius_base_le (R₀ j : ℕ) : R₀≤exteriorDyadicRadius R₀ j := by
  simpa only [exteriorDyadicRadius,one_mul] using Nat.mul_le_mul_right R₀ (Nat.one_le_two_pow (n:=j))

theorem exterior_dyadic_radius_succ (R₀ j : ℕ) :
    exteriorDyadicRadius R₀ (j+1)=2*exteriorDyadicRadius R₀ j := by
  unfold exteriorDyadicRadius
  rw [pow_succ]
  ring

theorem exterior_thermal_commutator_term_bound {A : Type*} [NormedRing A]
    (S : A) (P : ℕ→A) (hS : ‖S‖≤1) (hP : ∀j,‖P j‖≤1)
    (R₀ : ℕ) (hR₀ : 0<R₀) (F a : ℝ) (hF : 0≤F) (ha : 0<a)
    (h : ∀ j, let r := (exteriorDyadicRadius R₀ j:ℝ)
      ‖purificationTransportIterate S P (j+1)‖≤
        (F*Real.exp (-a*r)+exteriorThermalSourcePrefactor*Real.exp (-r/2))/2+
          2*‖S‖*((j:ℝ)*Real.exp (-r/2))) :
    let μ := min (a/2) (1/8)
    let C := 2*Real.exp (μ*(R₀:ℝ))+F+exteriorThermalSourcePrefactor+16
    ∀j, ‖purificationTransportTerm S P j‖≤C*Real.exp (-μ*(exteriorDyadicRadius R₀ j:ℝ)) := by
  intro μ C j
  have hμ : 0<μ := lt_min (by positivity) (by norm_num)
  have hμ₁ : μ≤a/2 := min_le_left ..
  have hμ₂ : μ≤1/8 := min_le_right ..
  have hC : 2*Real.exp (μ*(R₀:ℝ))≤C := by
    dsimp only [C]
    linarith only [hF,exterior_thermal_prefactor_nonneg]
  have hC' : F+exteriorThermalSourcePrefactor+16≤C := by
    dsimp only [C]
    linarith only [show (0:ℝ)≤2*Real.exp (μ*(R₀:ℝ)) by positivity]
  cases j with
  | zero =>
    have h0 := (exterior_transport_term_norm_le S P 0 (hP 0)).trans
      (mul_le_mul_of_nonneg_left hS (by norm_num : (0:ℝ)≤2))
    simp only [mul_one] at h0
    simp only [exteriorDyadicRadius,pow_zero,one_mul]
    refine h0.trans ?_
    calc
      (2:ℝ) = (2*Real.exp (μ*(R₀:ℝ)))*Real.exp (-μ*(R₀:ℝ)) := by
        rw [mul_assoc,←Real.exp_add,show μ*(R₀:ℝ)+ -μ*(R₀:ℝ)=0 by ring,Real.exp_zero,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
  | succ j =>
    let r := (exteriorDyadicRadius R₀ j:ℝ)
    have hr : 0≤r := Nat.cast_nonneg _
    have hj : (j:ℝ)≤r := by dsimp only [r]; exact_mod_cast exterior_dyadic_radius_ge R₀ hR₀ j
    have hsmall : r*Real.exp (-r/2)≤4*Real.exp (-r/4) := by
      have he := Real.add_one_le_exp (r/4)
      calc
        _ ≤ (4*Real.exp (r/4))*Real.exp (-r/2) :=
          mul_le_mul_of_nonneg_right (by linarith only [he]) (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc,←Real.exp_add]; congr 2; ring
    have he₁ : Real.exp (-a*r)≤Real.exp (-μ*(2*r)) := Real.exp_le_exp.mpr
      (by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hμ₁)])
    have he₂ : Real.exp (-r/2)≤Real.exp (-μ*(2*r)) := Real.exp_le_exp.mpr
      (by nlinarith only [hr,mul_nonneg hr (sub_nonneg.mpr hμ₂)])
    have he₃ : Real.exp (-r/4)≤Real.exp (-μ*(2*r)) := Real.exp_le_exp.mpr
      (by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hμ₂)])
    have hLast : ‖S‖*((j:ℝ)*Real.exp (-r/2))≤4*Real.exp (-μ*(2*r)) := by
      calc
        _ ≤ 1*(r*Real.exp (-r/2)) := mul_le_mul hS
          (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le) (by positivity) zero_le_one
        _ ≤ _ := by simpa using hsmall.trans (mul_le_mul_of_nonneg_left he₃ (by norm_num))
    rw [exterior_dyadic_radius_succ]
    push_cast
    change ‖purificationTransportTerm S P (j+1)‖≤C*Real.exp (-μ*(2*r))
    calc
      _ ≤ 2*‖purificationTransportIterate S P (j+1)‖ :=
        exterior_transport_term_norm_le S P (j+1) (hP _)
      _ ≤ 2*((F*Real.exp (-a*r)+exteriorThermalSourcePrefactor*Real.exp (-r/2))/2+
          2*‖S‖*((j:ℝ)*Real.exp (-r/2))) := mul_le_mul_of_nonneg_left (h j) (by norm_num)
      _ ≤ (F+exteriorThermalSourcePrefactor+16)*Real.exp (-μ*(2*r)) := by
        have h₁ := mul_le_mul_of_nonneg_left he₁ hF
        have h₂ := mul_le_mul_of_nonneg_left he₂ exterior_thermal_prefactor_nonneg
        linarith only [h₁,h₂,hLast]
      _ ≤ _ := mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le

end TFIMCKG
