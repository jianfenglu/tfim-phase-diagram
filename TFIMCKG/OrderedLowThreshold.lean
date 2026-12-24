module
public import TFIMCKG.OrderedCanonicalLineLimit

/-! Lower the source magnetization threshold before using the quadratic
FK two-point floor as a short-arm seed. This prevents an unjustified
replacement of the two-point lower bound by a linear one. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

def orderedLowThreshold (p q : ℝ) : ℝ := min 1 (min p q) / 2

theorem orderedLowThreshold_valid {p q : ℝ} (hp : 0<p) (hq : 0<q) :
    let m := orderedLowThreshold p q
    0<m ∧ m<p ∧ 3*m/4<q ∧ 3*m/4≤1 := by
  let c := min 1 (min p q)
  have hc : 0<c := lt_min (by norm_num) (lt_min hp hq)
  have hcp : c≤p := (min_le_right _ _).trans (min_le_left _ _)
  have hcq : c≤q := (min_le_right _ _).trans (min_le_right _ _)
  have hc₁ : c≤1 := min_le_left _ _
  change 0<c/2 ∧ c/2<p ∧ 3*(c/2)/4<q ∧ 3*(c/2)/4≤1
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem orderedCanonicalLineIntegral_eventually_calibrated (u v g m : ℝ)
    (hu : 0≤u) (huv : u<v) (hg : 0<g) (hm : 0<m)
    (h : ∀ s ∈ Set.Ioc (0:ℝ) v,
      Tendsto (fun R => orderedCanonicalLineResponse R v g s) atTop (𝓝 0)) :
    ∀ᶠ R : ℕ in atTop,
      |∫ s in (0:ℝ)..v, orderedCanonicalLineResponse R v g s| < (2*m^2*(v-u))/8 := by
  have hv := hu.trans huv.le
  have hε : 0<(2*m^2*(v-u))/8 := by
    exact div_pos (mul_pos (mul_pos (by norm_num) (pow_pos hm _)) (sub_pos.mpr huv)) (by norm_num)
  have H := orderedCanonicalLineResponse_integral_tendsto v g v hv hg hv h
  have H' : Tendsto (fun R => |∫ s in (0:ℝ)..v, orderedCanonicalLineResponse R v g s|) atTop (𝓝 0) := by
    simpa only [abs_zero] using H.abs
  simpa using H'.eventually_lt_const hε

end TFIMCKG
