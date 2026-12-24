module

public import TFIMCKG.NewResults.Surface.PhysicalIncrement
public import Mathlib.Analysis.Complex.Trigonometric
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Surface increments in bare-rod normalization

Appendix I.1.1, p. 106, L4514, and J.4, pp. 126–127, L5069–5097.
Dividing the TFIM trace by `(2 cosh g)^(W*h)` shifts both pressure
limits by the same amount per site. The surface correction and the
normalized transfer trace are unchanged.
-/

public section
namespace TFIMCKG
open Filter Topology

/-- The logarithm of the trace with one bare-rod factor removed per site. -/
theorem thermalCylinderLogZ_bare_eq (K g X Y : ℝ) (W h : ℕ) :
    Real.log (partitionFunction (graphTFIM (cylinderSrc (w := W) (h := h)) cylinderDst
      (cylinderCoupling K X Y) g) / (2 * Real.cosh g) ^ (W * h)) =
    thermalCylinderLogZ K g X Y W h - (W : ℝ) * h * Real.log (2 * Real.cosh g) := by
  have hpos := mul_pos (by norm_num : (0 : ℝ) < 2) (Real.cosh_pos g)
  rw [Real.log_div (partitionFunction_pos _ (graphTFIM_isHermitian _ _ _ _)).ne'
    (pow_ne_zero _ hpos.ne'), Real.log_pow, Nat.cast_mul, thermalCylinderLogZ]

/-- The bulk and free-height rates in the normalization of (J.17).
The surface sequence satisfies (J.15), (J.16) and (J.18). The quotient
in the first orientation of (J.17) is the actual limit of mesh traces. -/
theorem critical_bare_surface_increment_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    let Z (Y : ℝ) (W h : ℕ) := partitionFunction (graphTFIM (cylinderSrc (w := W) (h := h))
      cylinderDst (cylinderCoupling K K Y) g) / (2 * Real.cosh g) ^ (W * h)
    ∃ (P t : ℝ) (α : ℕ → ℝ),
      Tendsto (fun n : ℕ => Real.log (Z K n n) / (n : ℝ)^2) atTop (𝓝 P) ∧
      (∀ h : ℕ, 1 ≤ h → Tendsto (fun W : ℕ => Real.log (Z 0 W h) / W)
        atTop (𝓝 (h * P + α h))) ∧
      (∀ W h : ℕ, 3 ≤ W → 1 ≤ h → ∀ S : ∀ M, TransferSpectrum (cylinderTransfer K g 0 h M),
        Tendsto (fun M => (cylinderTransfer K g 0 h M ^ W).trace / (S M).root ^ W)
          atTop (𝓝 (Z 0 W h / Real.exp (W * (h * P + α h))))) ∧
      AntitoneOn α (Set.Ici 1) ∧ Tendsto α atTop (𝓝 t) ∧ t ∈ Set.Icc (-K) 0 ∧
      (∀ d j : ℕ, 1 ≤ d → 1 ≤ j →
        α d - α (j*d) ∈ Set.Icc 0 (((j : ℝ) - 1) * (α d - α (2*d)))) ∧
      ∃ (m : ℕ) (c : ℝ), 5 ≤ m ∧ 0 < c ∧ ∀ d : ℕ, 1 ≤ d →
        c / d ≤ α d - α (2*d) ∧ c / d ≤ α d - t ∧
        c / d ≤ α d + α ((2*m+1)*d) - 2 * α ((m+1)*d) := by
  intro K Z
  obtain ⟨p, P, t, hp, hP, _, hanti, ht, ht', hsec, hi⟩ :=
    critical_surface_increment_of_inputs hBG g hg
  let b := Real.log (2 * Real.cosh g)
  let α (h : ℕ) := p h - h * P
  have he (Y : ℝ) (W h : ℕ) :
      Real.log (Z Y W h) = thermalCylinderLogZ K g K Y W h - (W : ℝ) * h * b :=
    thermalCylinderLogZ_bare_eq _ _ _ _ _ _
  have hr (h : ℕ) : h * (P - b) + α h = p h - h * b := by dsimp only [α]; ring
  refine ⟨P - b, t, α, ?_, ?_, ?_, hanti, ht, ht', hsec, hi⟩
  · refine (hP.sub_const b).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [he, ← sq, sub_div, mul_div_cancel_left₀ _ (by positivity : (n : ℝ)^2 ≠ 0)]
  · intro h hh
    rw [hr]
    refine ((hp h hh).sub_const (h * b)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with W hW
    rw [he, mul_assoc, sub_div, mul_div_cancel_left₀ _ (by positivity : (W : ℝ) ≠ 0)]
  · intro W h hW hh S
    have hz : 0 < Z 0 W h :=
      div_pos (partitionFunction_pos _ (graphTFIM_isHermitian _ _ _ _))
        (pow_pos (mul_pos (by norm_num) (Real.cosh_pos g)) _)
    rw [hr, ← Real.exp_log hz, ← Real.exp_sub, he,
      show thermalCylinderLogZ K g K 0 W h - (W : ℝ) * h * b - W * (p h - h * b) =
        thermalCylinderLogZ K g K 0 W h - W * p h by ring]
    exact thermalCylinderLogZ_normalized_trace_tendsto (tfim_thermalCriticalCoupling_pos hg.le).le
      hg (hp h hh) (by omega) S

end TFIMCKG
