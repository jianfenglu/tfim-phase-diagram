module
public import TFIMCKG.Unconditional.Slope.Mesh
public import TFIMCKG.FieldCutThermodynamicLimit

/-! A bounded positive-field slope along any sequence tending to zero
controls the zero-field integrated susceptibility. The time-mesh limit
is taken first, at each fixed positive field and each fixed volume. -/
public section
namespace TFIMCKG
open Filter
open scoped Topology

namespace Slope

/-- Finite-volume linear response with explicit error, valid also at K = 0. -/
theorem criticalTimeSusceptibility_response (L : ℕ) (b : Boundary)
    {K g v : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (hv : 0 ≤ v) (x : Site L)
    (hsmall : v * Fintype.card (Site L) ≤ 1) :
    v * criticalTimeSusceptibility L b K g x ≤
      Real.exp (v * Fintype.card (Site L)) * tfimLongitudinalFiniteMean L b K g v x +
        (v * Fintype.card (Site L))^2 := by
  have hχ := criticalMeshSusceptibility_tendsto L b K g hK hg x
  have hm := orderedLocalGhostMeshMean_tendsto (spinSpatialSrc (L := L) (b := b))
    spinSpatialDst id (fun _ => K) (fun _ => v) g hg x (fun _ => 0)
  rw [← fieldGhost_quantumMean_eq]
  exact le_of_tendsto_of_tendsto' (hχ.const_mul v) ((hm.const_mul _).add_const _)
    (fun M => criticalMeshSusceptibility_response L M b hK hg hv x hsmall)

/-- The same slope constant bounds the susceptibility of every centered box. -/
theorem centered_le_slope (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (C : ℝ) (h : ℕ → ℝ) (hp : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝 0))
    (hs : ∀ n, thermalInfinitePositiveField K g (h n) ≤ C * h n) (R : ℕ) :
    disorderedCenteredTimeSusceptibility K g R ≤ C := by
  let A : ℝ := Fintype.card (Site (2*R+1))
  have hA : Tendsto (fun n => h n * A) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const A
  have hlim : Tendsto (fun n => Real.exp (h n * A) * C + h n * A^2) atTop (𝓝 C) := by
    simpa only [Real.exp_zero, one_mul, zero_mul, add_zero] using
      (hA.rexp.mul_const C).add (ht.mul_const (A^2))
  apply ge_of_tendsto hlim
  filter_upwards [hA.eventually_le_const zero_lt_one] with n hn
  have hv := (hp n).le
  have hm : thermalCenteredMean R K g (h n) ≤ C * h n :=
    ((thermalCenteredMean_volume_mono hK hg.le hv).ge_of_tendsto
      (thermalPositiveField_tendsto hK hg.le hv) R).trans (hs n)
  apply (mul_le_mul_iff_right₀ (hp n)).mp
  calc
    _ ≤ Real.exp (h n * A) * thermalCenteredMean R K g (h n) + (h n * A)^2 :=
      criticalTimeSusceptibility_response _ .free hK hg hv (criticalBoxCenter R) hn
    _ ≤ Real.exp (h n * A) * (C * h n) + (h n * A)^2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le) _
    _ = _ := by ring

end Slope

/-- Bounded small-field slope implies finite infinite-volume susceptibility
on the physical free boxes, for every nonnegative coupling. -/
theorem finite_susceptibility_of_slope (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (hs : ∃ C : ℝ, ∃ h : ℕ → ℝ, (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ n, thermalInfinitePositiveField K g (h n) ≤ C * h n) :
    DisorderedInfiniteSusceptibilityFinite K g := by
  obtain ⟨C,h,hp,ht,hb⟩ := hs
  refine ⟨C, ?_⟩
  rintro _ ⟨R,rfl⟩
  exact Slope.centered_le_slope K g hK hg C h hp ht hb R

end TFIMCKG
