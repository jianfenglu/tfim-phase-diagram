module
public import TFIMCKG.ExteriorTiltedCubicFarActive

/-! Uniform near/far source coefficient extracted from the literal
common-clock prefix and high/low comparison. All coefficients are
independent of Λ and of the exterior matrix. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator

theorem exterior_tilt_cubic_clock_coeff_rate (M C c D : ℝ) (r : ℕ) (B a : ℝ)
    (hM : 0≤M) (hC : 0≤C) (hc : 0<c) (hD : 0<D) (hB : 0≤B) (ha : 0<a) :
    ∃ P β : ℝ,0≤P ∧ 0<β ∧ ∀ℓ : ℕ,1≤ℓ →
      0≤exteriorTiltClockSlabCoeff M C c D r B a ℓ ∧
      exteriorTiltClockSlabCoeff M C c D r B a ℓ≤P*
        Real.exp (-β*Real.sqrt (Real.sqrt (ℓ:ℝ))) := by
  let θ := exteriorTiltMinVelocityFraction M
  have hθ : 0<θ := (exterior_tilt_min_velocity_fraction M 0 0 hM (by simpa using hM)).1
  let a₀ := min a (1/4:ℝ)/2
  have ha₀ : 0<a₀ := by unfold a₀; positivity
  let p := exteriorTiltClockPrefix r B a
  have hp : 0≤p := by
    unfold p exteriorTiltClockPrefix exteriorThermalSourcePrefactor
    exact div_nonneg (by positivity)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha₀.le)))
  let A := (2*sechExpMoment Real.pi)^2*(2+10*(2*(r:ℝ)+1)^2*M)
  let H := C*(1+2/(c/4)+2/(c/4)^2)
  let γ := a₀/Real.sqrt (Real.sqrt D)
  let β := min (θ/2) (min (a/2) (min (c/4) γ))
  have hβ : 0<β := by unfold β γ; positivity
  have hA : 0≤A := by unfold A; positivity
  have hH : 0≤H := by unfold H; positivity
  let P := A+B/2+2*H*p+2*(p*Real.exp a₀)
  refine ⟨P,β,by unfold P; positivity,hβ,?_⟩
  intro ℓ hℓ
  let z := Real.sqrt (Real.sqrt (ℓ:ℝ))
  have hz : 0≤z := Real.sqrt_nonneg _
  have hℓ' : (1:ℝ)≤(ℓ:ℝ) := by exact_mod_cast hℓ
  have hroot : z≤(ℓ:ℝ) := by
    have hq : (ℓ:ℝ)≤(ℓ:ℝ)^2 := by
      nlinarith only [mul_nonneg
        (show 0≤(ℓ:ℝ)-1 by linarith only [hℓ']) (Nat.cast_nonneg (α:=ℝ) ℓ)]
    have h : Real.sqrt (ℓ:ℝ)≤(ℓ:ℝ) := (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg _,hq⟩
    exact (Real.sqrt_le_sqrt h).trans h
  have he (b : ℝ) (hh : 0≤b) (hb : β≤b) :
      Real.exp (-b*(ℓ:ℝ))≤Real.exp (-β*z) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hroot hh,mul_le_mul_of_nonneg_right hb hz]
  have he' : Real.exp (-a₀*Real.sqrt (Real.sqrt ((ℓ:ℝ)/D)))≤Real.exp (-β*z) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_div (Real.sqrt_nonneg _)]
    apply Real.exp_le_exp.mpr
    have hγ : β≤γ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h := mul_le_mul_of_nonneg_right hγ hz
    unfold γ at h
    change -a₀*(z/Real.sqrt (Real.sqrt D))≤_
    linarith only [h,show -a₀*(z/Real.sqrt (Real.sqrt D))=-(a₀/Real.sqrt (Real.sqrt D)*z) by ring]
  change 0≤A*Real.exp (-(θ/2)*(ℓ:ℝ))+(B/2)*Real.exp (-(a/2)*(ℓ:ℝ))+
    2*(H*Real.exp (-(c/4)*(ℓ:ℝ)))*p+2*(p*Real.exp a₀)*
      Real.exp (-a₀*Real.sqrt (Real.sqrt ((ℓ:ℝ)/D))) ∧ _
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ A*Real.exp (-β*z)+(B/2)*Real.exp (-β*z)+2*(H*Real.exp (-β*z))*p+
        2*(p*Real.exp a₀)*Real.exp (-β*z) := by
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (he (θ/2) (by positivity) (min_le_left _ _)) hA)
        (mul_le_mul_of_nonneg_left (he (a/2) (by positivity)
          ((min_le_right _ _).trans (min_le_left _ _))) (by positivity)))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (he (c/4) (by positivity)
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hH) (by norm_num)) hp))
        (mul_le_mul_of_nonneg_left he' (by positivity))
    _ = _ := by unfold P; ring

theorem exterior_tilt_cubic_near_clock_rate (M C c D : ℝ) (r : ℕ) (B a : ℝ)
    (hM : 0≤M) (hC : 0≤C) (hc : 0<c) (hD : 0<D) (hB : 0≤B) (ha : 0<a) :
    ∃ P β : ℝ,0≤P ∧ 0<β ∧ ∀R : ℕ,16≤R →
      exteriorTiltClockSlabCoeff M C c D r B a (R/8)≤P*
        Real.exp (-β*Real.sqrt (Real.sqrt (R:ℝ))) := by
  obtain ⟨P,β,hP,hβ,h⟩ := exterior_tilt_cubic_clock_coeff_rate M C c D r B a hM hC hc hD hB ha
  let d := Real.sqrt (Real.sqrt 16)
  refine ⟨P,β/d,hP,by unfold d; positivity,?_⟩
  intro R hR
  apply (h (R/8) (by omega)).2.trans
  apply mul_le_mul_of_nonneg_left _ hP
  apply Real.exp_le_exp.mpr
  have hN : (R:ℝ)/16≤((R/8:ℕ):ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    exact_mod_cast (show R≤(R/8)*16 by omega)
  have hz := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hN)
  rw [Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_div (Real.sqrt_nonneg _)] at hz
  have hx := mul_le_mul_of_nonneg_left hz hβ.le
  unfold d
  linarith only [hx,show -(β/Real.sqrt (Real.sqrt 16))*Real.sqrt (Real.sqrt (R:ℝ))=
    -(β*(Real.sqrt (Real.sqrt (R:ℝ))/Real.sqrt (Real.sqrt 16))) by ring]

end TFIMCKG
