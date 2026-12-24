module
public import TFIMCKG.ExteriorTiltedPlanarLabelCollar
public import TFIMCKG.ExteriorFarTFIMHeatAndSource
public import TFIMCKG.TransportStretchedTail

/-! Absorb the actual central-cut volume factor into the exponential,
uniformly over free/periodic lattice and the arbitrary exterior tilt. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator
variable {L : ℕ}

private theorem exterior_tilt_quad_mul_exp_neg_le (a x : ℝ) (ha : 0<a) (hx : 0≤x) :
    (x+1)^2*Real.exp (-a*x)≤1+2/a+2/a^2 := by
  have hax := mul_nonneg ha.le hx
  have h0 : (1:ℝ)≤Real.exp (a*x) := Real.one_le_exp hax
  have h1 : a*x≤Real.exp (a*x) := by linarith only [Real.add_one_le_exp (a*x)]
  have h2 : (a*x)^2/2≤Real.exp (a*x) := by
    have hh := Real.pow_div_factorial_le_exp (a*x) hax 2
    norm_num [Nat.factorial] at hh
    exact hh
  have h1' : x≤(1/a)*Real.exp (a*x) := by
    rw [show (1/a)*Real.exp (a*x)=Real.exp (a*x)/a by ring]
    exact (le_div_iff₀ ha).mpr (by linarith only [h1])
  have h2' : x^2≤(2/a^2)*Real.exp (a*x) := by
    rw [show (2/a^2)*Real.exp (a*x)=(2*Real.exp (a*x))/a^2 by ring]
    apply (le_div_iff₀ (pow_pos ha 2)).mpr
    nlinarith only [h2]
  have hsum : (x+1)^2≤(1+2/a+2/a^2)*Real.exp (a*x) := by
    have h1'' : 2*x≤(2/a)*Real.exp (a*x) := by
      convert mul_le_mul_of_nonneg_left h1' (by norm_num : (0:ℝ)≤2) using 1 <;> ring
    nlinarith only [h0,h1'',h2']
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hsum

/-- Controls the exact collar coefficient in the verified far-term bound.
The cut clearance R-1-r is a truncated natural quantity throughout,
so this also holds for empty/small collars and tiny tori. -/
theorem exterior_tilt_uniform_central_exponential {M θ : ℝ} (hM : 0≤M) (hθ : 0<θ)
    (b : Boundary) (x : Site L) (r R : ℕ) (hr : 2*r≤R)
    (a : ℝ) (ha : 0≤a) :
    (2+10*((spinLightConeBall b x r).card:ℝ)*M)*a*
      Real.exp (-θ*((R-1-r:ℕ):ℝ)) ≤
    ((2+10*M)*(1+2/(θ/4)+2/(θ/4)^2)*Real.exp θ)*a*
      Real.exp (-(θ/4)*(R:ℝ)) := by
  have hcard : ((spinLightConeBall b x r).card:ℝ)≤(2*(r:ℝ)+1)^2 := by
    exact_mod_cast card_spinLightConeBall_le_square b x r
  have hrr : 2*(r:ℝ)≤(R:ℝ) := by exact_mod_cast hr
  have hΔ : (R:ℝ)/2-1≤((R-1-r:ℕ):ℝ) := by
    have hh : R ≤ (R-1-r)+1+r := by omega
    have hh' : (R:ℝ) ≤ ((R-1-r:ℕ):ℝ)+1+(r:ℝ) := by exact_mod_cast hh
    linarith only [hh',hrr]
  have hC : 2+10*((spinLightConeBall b x r).card:ℝ)*M≤(2+10*M)*((R:ℝ)+1)^2 := by
    have hCC : ((spinLightConeBall b x r).card:ℝ)≤((R:ℝ)+1)^2 := by
      apply hcard.trans
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hrr]) 2
    have hR1 : (1:ℝ)≤((R:ℝ)+1)^2 := by
      exact one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) R] : (1:ℝ)≤(R:ℝ)+1)
    nlinarith only [mul_le_mul_of_nonneg_right hCC hM,hR1]
  have hu := exterior_tilt_quad_mul_exp_neg_le (θ/4) (R:ℝ) (by positivity) (by positivity)
  have he : Real.exp (-θ*((R-1-r:ℕ):ℝ))≤Real.exp (θ-(θ/2)*(R:ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hΔ hθ.le]
  have hexp :
      Real.exp (θ-(θ/2)*(R:ℝ)) =
        Real.exp θ*Real.exp (-(θ/4)*(R:ℝ))*Real.exp (-(θ/4)*(R:ℝ)) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ ((2+10*M)*((R:ℝ)+1)^2)*a*Real.exp (θ-(θ/2)*(R:ℝ)) := by
      gcongr
    _ = (2+10*M)*a*Real.exp θ*Real.exp (-(θ/4)*(R:ℝ))*
      (((R:ℝ)+1)^2*Real.exp (-(θ/4)*(R:ℝ))) := by rw [hexp]; ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq
      ring

end TFIMCKG
