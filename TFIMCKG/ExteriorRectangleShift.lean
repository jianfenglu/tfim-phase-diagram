module
public import TFIMCKG.ExteriorTimeMultiplierBoundary
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The exact whole-line contour shift for a strip-analytic integrand,
after the elementary vertical-edge decay has been supplied. This
avoids any appeal to compactly supported smooth approximations. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set Filter
open scoped Topology Interval

theorem exterior_rectangle_shift_of_edges (f : ℂ→ℂ) (a : ℝ)
    (hd : ∀ z : ℂ, |z.im|≤|a| → DifferentiableAt ℂ f z)
    (h₀ : Integrable (fun x : ℝ=>f x))
    (h₁ : Integrable (fun x : ℝ=>f ((x:ℂ)+(a:ℂ)*Complex.I)))
    (hV₀ : Tendsto (fun R : ℝ=>∫ y in (0:ℝ)..a,f ((R:ℂ)+(y:ℂ)*Complex.I)) atTop (𝓝 0))
    (hV₁ : Tendsto (fun R : ℝ=>∫ y in (0:ℝ)..a,f ((-R:ℝ)+(y:ℂ)*Complex.I)) atTop (𝓝 0)) :
    (∫ x : ℝ,f x)=(∫ x : ℝ,f ((x:ℂ)+(a:ℂ)*Complex.I)) := by
  have hrect (R : ℝ) :
      (∫ x in (-R)..R,f x) - (∫ x in (-R)..R,f ((x:ℂ)+(a:ℂ)*Complex.I)) +
        Complex.I • (∫ y in (0:ℝ)..a,f ((R:ℂ)+(y:ℂ)*Complex.I)) -
        Complex.I • (∫ y in (0:ℝ)..a,f ((-R:ℝ)+(y:ℂ)*Complex.I))=0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-R,0⟩ ⟨R,a⟩
      (fun z hz=>?_)
    · simpa using h
    · apply (hd z _).differentiableWithinAt
      have H : z.im∈uIcc (0:ℝ) a := hz.2
      rcases Set.mem_uIcc.mp H with ⟨hp,hq⟩|⟨hp,hq⟩
      · exact (abs_of_nonneg hp).trans_le (hq.trans (le_abs_self a))
      · rw [abs_of_nonpos hq,abs_of_nonpos (hp.trans hq)]
        exact neg_le_neg hp
  have hL := intervalIntegral_tendsto_integral h₀ tendsto_neg_atTop_atBot tendsto_id
  have hR := intervalIntegral_tendsto_integral h₁ tendsto_neg_atTop_atBot tendsto_id
  have hV₀' := tendsto_const_nhds.smul hV₀ (c:=Complex.I)
  have hV₁' := tendsto_const_nhds.smul hV₁ (c:=Complex.I)
  have h := ((hL.sub hR).add hV₀').sub hV₁'
  simp only [smul_zero,add_zero,sub_zero] at h
  change Tendsto (fun R : ℝ =>
      (∫ x in (-R)..R,f x) - (∫ x in (-R)..R,f ((x:ℂ)+(a:ℂ)*Complex.I)) +
        Complex.I • (∫ y in (0:ℝ)..a,f ((R:ℂ)+(y:ℂ)*Complex.I)) -
        Complex.I • (∫ y in (0:ℝ)..a,f ((-R:ℝ)+(y:ℂ)*Complex.I))) atTop _ at h
  simp_rw [hrect] at h
  exact sub_eq_zero.mp (tendsto_nhds_unique h tendsto_const_nhds)

end TFIMCKG
