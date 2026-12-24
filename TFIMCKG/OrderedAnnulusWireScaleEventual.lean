module
public import TFIMCKG.OrderedAnnulusWireColorCalibration
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Deterministic large-n fits through the rounded logarithmic
annular window. Constants in the finite reference remain fixed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology

theorem orderedAnnulus_wire_scale_eventually (D : ℝ) (hD : 0<D) (w d pad : ℕ) (c₁ c₂ c₃ : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let a := orderedAnnulusWindowSize D n
      let R := orderedAnnulusGapSize D n+w+d
      0<a ∧ 80*w≤n ∧ 20*(R+pad+a+1)≤n ∧
        (1/c₁)^4≤(n:ℝ) ∧ (1/c₂)^4≤(n:ℝ) ∧ (1/c₃)^4≤(n:ℝ) := by
  let H := w+d+pad+5
  let C : ℝ := 8*D+1+H
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow : Tendsto (fun n : ℕ => (n:ℝ)^((7/8):ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/8)).comp hCast
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_ge_atTop (80*w),
    hGrow.eventually (eventually_ge_atTop (80*C)),
    hCast.eventually (eventually_ge_atTop ((1/c₁)^4)),
    hCast.eventually (eventually_ge_atTop ((1/c₂)^4)),
    hCast.eventually (eventually_ge_atTop ((1/c₃)^4))] with n hn hw hGrow' hc₁ hc₂ hc₃
  dsimp only
  let a := orderedAnnulusWindowSize D n
  let R := orderedAnnulusGapSize D n+w+d
  have ha : 0<a := by
    unfold a orderedAnnulusWindowSize
    rw [Nat.ceil_pos]
    exact mul_pos hD (Real.log_pos (by exact_mod_cast (by omega : 1<n)))
  have hN : 0<(n:ℝ) := by positivity
  have hA : (a:ℝ)+(H:ℝ)≤C*(n:ℝ)^((1/8):ℝ) :=
    orderedAnnulus_logColorBound hD.le (by omega) H
  have hArith : R+pad+a+1≤4*(a+H) := by
    change 3*a+4+w+d+pad+a+1≤4*(a+H)
    unfold H
    omega
  have hArith' : ((R+pad+a+1:ℕ):ℝ)≤4*((a:ℝ)+(H:ℝ)) := by exact_mod_cast hArith
  have hFrac : (n:ℝ)^((7/8):ℝ)*(n:ℝ)^((1/8):ℝ) = (n:ℝ) := by
    rw [← Real.rpow_add hN,show (7/8:ℝ)+(1/8:ℝ)=1 by norm_num,Real.rpow_one]
  have hRoom : (20:ℝ)*((R+pad+a+1:ℕ):ℝ)≤(n:ℝ) := by
    calc
      _ ≤ 80*((a:ℝ)+(H:ℝ)) := by linarith only [hArith']
      _ ≤ (80*C)*(n:ℝ)^((1/8):ℝ) := by linarith only [mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤80)]
      _ ≤ (n:ℝ)^((7/8):ℝ)*(n:ℝ)^((1/8):ℝ) := mul_le_mul_of_nonneg_right hGrow' (by positivity)
      _ = _ := hFrac
  exact ⟨ha,hw,by exact_mod_cast hRoom,hc₁,hc₂,hc₃⟩

end TFIMCKG
