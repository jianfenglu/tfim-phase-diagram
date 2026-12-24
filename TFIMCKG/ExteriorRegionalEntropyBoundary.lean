module
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A tangent-disk boundary estimate for the entropy-production strip
interpolant. Unlike a conformal strip proof, this uses only the Schwarz
lemma on a single disk; a direction-independent positive constant suffices
for the regional clocks. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Metric Set Filter
open scoped Topology

private theorem regional_square_norm_real_shift (z : ℂ) (A : ℝ) (hA : 0≤A)
    (hz : 0≤z.re) : ‖z-(A:ℂ)‖≤‖z+(A:ℂ)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.sub_im,Complex.add_im,
    Complex.ofReal_im,sub_zero,add_zero]
  nlinarith only [mul_nonneg hA hz]

/-- The disk is tangent to the left edge of the interpolation strip at
zero. Its center (1/2) is the square-root overlap point. -/
theorem regional_positive_half_disk_boundary (g : ℂ→ℂ) (A : ℝ) (hA : 0<A)
    (hmid : g (1/2:ℂ)=(A:ℂ))
    (hg : DifferentiableOn ℂ g (ball (1/2:ℂ) (1/2:ℝ)))
    (hpos : ∀ z∈ball (1/2:ℂ) (1/2:ℝ),0≤(g z).re) :
    ∀ x : ℝ,0<x → x<1/2 →
      2*x≤1+((g (x:ℂ)-(A:ℂ))/(g (x:ℂ)+(A:ℂ))).re := by
  let F (z : ℂ) := (g z-(A:ℂ))/(g z+(A:ℂ))
  have hn z (hz : z∈ball (1/2:ℂ) (1/2:ℝ)) : g z+(A:ℂ)≠0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at he
    linarith only [hpos z hz,hA,he]
  have hzero : F (1/2:ℂ)=0 := by unfold F; rw [hmid,sub_self,zero_div]
  have hF : DifferentiableOn ℂ F (ball (1/2:ℂ) (1/2:ℝ)) :=
    (hg.sub_const _).div (hg.add_const _) hn
  have hmap : MapsTo F (ball (1/2:ℂ) (1/2:ℝ)) (closedBall (F (1/2:ℂ)) 1) := by
    intro z hz
    rw [hzero,mem_closedBall_zero_iff]
    unfold F
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hn z hz)),one_mul]
    exact regional_square_norm_real_shift (g z) A hA.le (hpos z hz)
  intro x hx hx'
  have hxnorm : dist (x:ℂ) (1/2:ℂ)=1/2-x := by
    rw [dist_eq_norm]
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,←Complex.ofReal_sub,Complex.norm_real]
    rw [Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hx')]
    ring
  have hxmem : (x:ℂ)∈ball (1/2:ℂ) (1/2:ℝ) := by
    rw [mem_ball,hxnorm]
    linarith only [hx]
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hF hmap hxmem
  rw [hzero,dist_zero_right,hxnorm] at hs
  have h := (abs_le.mp (Complex.abs_re_le_norm (F (x:ℂ)))).1
  change 2*x≤1+(F (x:ℂ)).re
  linarith only [hs,h]

/-- The conversion to a scalar derivative uses a right difference quotient;
no growth bound or spectral condition is required at the tangency point. -/
theorem regional_derivative_of_tangent_disk_lower (H : ℝ→ℝ) (d : ℝ)
    (h0 : H 0=0) (hd : HasDerivAt H d 0)
    (h : ∀x∈Ioo (0:ℝ) (1/2),2*x≤H x) : 2≤d := by
  have hl := hd.tendsto_slope_zero_right
  simp only [h0,zero_add,sub_zero,smul_eq_mul] at hl
  have he : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ),2≤x⁻¹*H x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))] with x h₁ h₂
    have hx : 0<x := h₁
    rw [←div_eq_inv_mul,le_div_iff₀ hx]
    exact h x ⟨hx,h₂⟩
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hl he

/-- A real-direction derivative of a positive-real-part analytic function
dominates its (real) midpoint value. This is the complete scalar piece of
the constant-one entropy/energy comparison. -/
theorem regional_positive_half_disk_midpoint_le_deriv (g : ℂ→ℂ) (A : ℝ) (d : ℂ)
    (hA : 0≤A) (hmid : g (1/2:ℂ)=(A:ℂ)) (h0 : g 0=0)
    (hg : DifferentiableOn ℂ g (ball (1/2:ℂ) (1/2:ℝ)))
    (hpos : ∀ z∈ball (1/2:ℂ) (1/2:ℝ),0≤(g z).re)
    (hd : HasDerivAt (fun x : ℝ=>g (x:ℂ)) d 0) :
    A≤d.re := by
  have hdg : Tendsto (fun x : ℝ=>(x:ℂ)⁻¹*g (x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 d) := by
    have he : (fun x : ℝ=>(x:ℂ)⁻¹*g (x:ℂ))=
        (fun x : ℝ=>x⁻¹ • (g ((0+x:ℝ):ℂ)-g ((0:ℝ):ℂ))) := by
      funext x
      rw [zero_add,Complex.ofReal_zero,h0,sub_zero]
      change _ = (((x⁻¹:ℝ):ℂ)*g (x:ℂ))
      rw [Complex.ofReal_inv]
    rw [he]
    exact hd.tendsto_slope_zero_right
  have hsmall : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ),x∈Ioo (0:ℝ) (1/2) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))] with x h₁ h₂
    exact ⟨h₁,h₂⟩
  have hball (x : ℝ) (hx : x∈Ioo (0:ℝ) (1/2)) : (x:ℂ)∈ball (1/2:ℂ) (1/2:ℝ) := by
    rw [mem_ball,dist_eq_norm]
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,←Complex.ofReal_sub,Complex.norm_real]
    rw [Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hx.2)]
    linarith only [hx.1]
  by_cases hA₁ : A=0
  · rw [hA₁]
    have hLim := (Complex.continuous_re.tendsto d).comp hdg
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hLim
    filter_upwards [hsmall] with x hx
    change 0≤(((x:ℂ)⁻¹)*g (x:ℂ)).re
    rw [←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hx.1.le) (hpos _ (hball x hx))
  · have ha : 0<A := lt_of_le_of_ne hA (Ne.symm hA₁)
    have hC₀ : Tendsto (fun x : ℝ => g (x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hq : Tendsto (fun x : ℝ=>g (x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (g ((0:ℝ):ℂ))) :=
        hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [Complex.ofReal_zero,h0] using hq
    have hC : Tendsto (fun x : ℝ => g (x:ℂ)+(A:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (A:ℂ)) := by
      simpa only [zero_add] using hC₀.add tendsto_const_nhds
    have hLim := (Complex.continuous_re.tendsto _).comp
      (hdg.div hC (Complex.ofReal_ne_zero.mpr hA₁))
    have hRes : 1≤(d/(A:ℂ)).re := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hLim
      filter_upwards [hsmall] with x hx
      have hh := regional_positive_half_disk_boundary g A ha hmid hg hpos x hx.1 hx.2
      have hz : g (x:ℂ)+(A:ℂ)≠0 := by
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hre
        linarith only [hre,ha,hpos _ (hball x hx)]
      have he : (1:ℂ)+(g (x:ℂ)-(A:ℂ))/(g (x:ℂ)+(A:ℂ)) =
          (2:ℂ)*(g (x:ℂ)/(g (x:ℂ)+(A:ℂ))) := by field_simp <;> ring
      have hre := congrArg Complex.re he
      have h2 : ((2:ℂ)*(g (x:ℂ)/(g (x:ℂ)+(A:ℂ)))).re =
          2*(g (x:ℂ)/(g (x:ℂ)+(A:ℂ))).re := by
        change ((((2:ℝ):ℂ)*(g (x:ℂ)/(g (x:ℂ)+(A:ℂ))))).re = _
        rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      rw [Complex.add_re,Complex.one_re,h2] at hre
      have hi : x≤(g (x:ℂ)/(g (x:ℂ)+(A:ℂ))).re := by linarith only [hh,hre]
      have hin := (one_le_div hx.1).mpr hi
      change 1≤((x:ℂ)⁻¹*g (x:ℂ)/(g (x:ℂ)+(A:ℂ))).re
      rw [mul_div_assoc,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
        zero_mul,sub_zero,←div_eq_inv_mul]
      exact hin
    rw [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,←div_eq_mul_inv] at hRes
    exact (one_le_div ha).mp hRes

/-- Infer the infinitesimal production bound from finite-time overlaps
without assuming any entropy production positivity separately. -/
theorem regional_production_ge_energy_of_finite_step
    (F E : ℝ→ℝ) (d e : ℝ) (hF₀ : F 0=0) (hE₀ : E 0=0)
    (hF : HasDerivAt F d 0) (hE : HasDerivAt E e 0)
    (h : ∀ t : ℝ,0<t → E t≤F t) : e≤d := by
  have hf := hF.tendsto_slope_zero_right
  have he := hE.tendsto_slope_zero_right
  apply le_of_tendsto_of_tendsto he hf
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0<t := ht
  simp only [zero_add,hF₀,hE₀,sub_zero,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h t ht') (inv_nonneg.mpr ht'.le)

end TFIMCKG
