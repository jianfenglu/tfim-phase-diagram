module

public import TFIMCKG.NewResults.Thermal.Cylinder
public import TFIMCKG.NewResults.Plateau.Rate
import TFIMCKG.NewResults.Surface.Distribution
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Physical cylinder growth at fixed height

Appendix J.4.1, p. 127, L5082–5094. The corrected log Perron root lies
between a difference quotient at lengths `W` and `2W` and the per-length
log partition at `W`. Both bounds become sharp as `W` tends to infinity.
This identifies the limit of the mesh roots from finite-volume partition
limits, for an arbitrary transverse seam. For the free seam we also pass
the midpoint inequality through both limits.
-/

public section
namespace TFIMCKG
open Filter Topology

variable {K g Y : ℝ}

private theorem cylinder_log_root_bounds {h M W : ℕ}
    (S : TransferSpectrum (cylinderTransfer K g Y h M)) (hW : 1 ≤ W) :
    let z := fun n : ℕ => cylinderLogZ K g K Y M n h + (n : ℝ) * h * graphTransferLogPerSite g M
    (z (W + W) - z W) / W ≤ Real.log S.root + h * graphTransferLogPerSite g M ∧
      Real.log S.root + h * graphTransferLogPerSite g M ≤ z W / W := by
  dsimp only
  rw [div_le_iff₀' (by positivity), le_div_iff₀' (by positivity),
    S.cylinderLogZ_eq hW, S.cylinderLogZ_eq (by omega : 1 ≤ W + W), Nat.cast_add]
  constructor
  · linarith only [S.excess_antitone (Nat.le_add_right W W)]
  · linarith only [S.excess_nonneg W]

/-- The physical log partition per unit length decreases with circumference. -/
theorem thermalCylinderLogZ_div_antitoneOn (hK : 0 ≤ K) (hg : 0 < g) (Y : ℝ) (h : ℕ) :
    AntitoneOn (fun W : ℕ => thermalCylinderLogZ K g K Y W h / W) (Set.Ici 1) := by
  intro m hm n hn hmn
  change 1 ≤ m at hm
  change 1 ≤ n at hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_of_tendsto_of_tendsto' ((cylinderLogZ_tendsto K g K Y hg n h).mul_const (m : ℝ))
    ((cylinderLogZ_tendsto K g K Y hg m h).mul_const (n : ℝ)) fun M => ?_
  obtain ⟨S⟩ := exists_cylinderSpectrum hK g Y h M
  rw [cylinderLogZ_eq_log_trace hn, cylinderLogZ_eq_log_trace hm]
  linarith only [S.log_trace_le hm hmn]

private theorem cylinder_growth_limit (hK : 0 ≤ K) (hg : 0 < g) (Y : ℝ) (h : ℕ) :
    ∃ p : ℝ, Tendsto (fun W : ℕ => thermalCylinderLogZ K g K Y W h / W) atTop (𝓝 p) ∧
      (∀ W : ℕ, 1 ≤ W → W * p ≤ thermalCylinderLogZ K g K Y W h) ∧
      ∀ S : ∀ M, TransferSpectrum (cylinderTransfer K g Y h M),
        Tendsto (fun M => Real.log (S M).root + h * graphTransferLogPerSite g M) atTop (𝓝 p) := by
  let Z (W : ℕ) := thermalCylinderLogZ K g K Y W h
  let f (W : ℕ) := Z W / W
  let R := f '' Set.Ici 1
  have ht (W : ℕ) := cylinderLogZ_tendsto K g K Y hg W h
  have hb : BddBelow R := by
    refine ⟨(Z (1 + 1) - Z 1) / (↑(1 : ℕ) : ℝ), ?_⟩
    rintro _ ⟨W, hW, rfl⟩
    refine le_of_tendsto_of_tendsto' (((ht (1 + 1)).sub (ht 1)).div_const (↑(1 : ℕ) : ℝ))
      ((ht W).div_const (W : ℝ)) fun M => ?_
    obtain ⟨S⟩ := exists_cylinderSpectrum hK g Y h M
    exact (cylinder_log_root_bounds S (le_refl 1)).1.trans (cylinder_log_root_bounds S hW).2
  let p := sInf R
  have hp : Tendsto f atTop (𝓝 p) :=
    Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici
      (thermalCylinderLogZ_div_antitoneOn hK hg Y h) hb
  have hl (W : ℕ) (hW : 1 ≤ W) : W * p ≤ Z W :=
    (le_div_iff₀' (by positivity : (0 : ℝ) < W)).mp (csInf_le hb ⟨W, hW, rfl⟩)
  refine ⟨p, hp, hl, fun S => tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    have he : p < 2 * p - a := by linarith only [ha]
    obtain ⟨W, hW, hw⟩ := ((eventually_ge_atTop 1).and (hp.eventually_lt_const he)).exists
    have hd : a < (Z (W + W) - Z W) / W := by
      have hu := hl (W + W) (by omega)
      rw [Nat.cast_add] at hu
      change Z W / W < 2 * p - a at hw
      rw [div_lt_iff₀' (by positivity)] at hw
      rw [lt_div_iff₀' (by positivity)]
      linarith only [hu, hw]
    have hz := ((ht (W + W)).sub (ht W)).div_const (W : ℝ)
    filter_upwards [hz.eventually_const_lt hd] with M hM
    exact hM.trans_le (cylinder_log_root_bounds (S M) hW).1
  · intro b hb'
    obtain ⟨W, hW, hw⟩ := ((eventually_ge_atTop 1).and (hp.eventually_lt_const hb')).exists
    filter_upwards [((ht W).div_const (W : ℝ)).eventually_lt_const hw] with M hM
    exact (cylinder_log_root_bounds (S M) hW).2.trans_lt hM

/-- A single growth rate at each height works for every choice of mesh
spectra. The time normalization is one correction per site. -/
theorem thermalCylinderLogZ_div_limit (hK : 0 ≤ K) (hg : 0 < g) (Y : ℝ) :
    ∃ p : ℕ → ℝ,
      (∀ h : ℕ, Tendsto (fun W : ℕ => thermalCylinderLogZ K g K Y W h / W) atTop (𝓝 (p h))) ∧
      (∀ W h : ℕ, 1 ≤ W → W * p h ≤ thermalCylinderLogZ K g K Y W h) ∧
      ∀ h : ℕ, ∀ S : ∀ M, TransferSpectrum (cylinderTransfer K g Y h M),
        Tendsto (fun M => Real.log (S M).root + h * graphTransferLogPerSite g M)
          atTop (𝓝 (p h)) := by
  choose p hp hl hs using cylinder_growth_limit hK hg Y
  exact ⟨p, hp, fun W h => hl h W, hs⟩

/-- Midpoint convexity of the actual TFIM log partition, with fixed
periodic circumference and positive free heights. -/
theorem thermalCylinderLogZ_free_midpoint (hK : 0 ≤ K) (hg : 0 < g) (W : ℕ)
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (habc : a + c = b + b) :
    2 * thermalCylinderLogZ K g K 0 W b ≤
      thermalCylinderLogZ K g K 0 W a + thermalCylinderLogZ K g K 0 W c := by
  refine le_of_tendsto_of_tendsto' ((cylinderLogZ_tendsto K g K 0 hg W b).const_mul 2)
    ((cylinderLogZ_tendsto K g K 0 hg W a).add (cylinderLogZ_tendsto K g K 0 hg W c))
    fun M => ?_
  have hr : (a : ℝ) + c = b + (b : ℝ) := by exact_mod_cast habc
  linarith only [cylinderLogZ_free_midpoint hK g M W ha hb hc habc,
    congrArg (fun x : ℝ => (W : ℝ) * x * graphTransferLogPerSite g M) hr]

/-- Any pointwise limit of the per-length free log partitions is midpoint convex. -/
theorem thermalCylinderLogZ_free_limit_midpoint (hK : 0 ≤ K) (hg : 0 < g) {p : ℕ → ℝ}
    (hp : ∀ h : ℕ, 1 ≤ h →
      Tendsto (fun W : ℕ => thermalCylinderLogZ K g K 0 W h / W) atTop (𝓝 (p h)))
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (habc : a + c = b + b) :
    2 * p b ≤ p a + p c := by
  refine le_of_tendsto_of_tendsto' ((hp b hb).const_mul 2) ((hp a ha).add (hp c hc)) fun W => ?_
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (thermalCylinderLogZ_free_midpoint hK hg W ha hb hc habc)
    (Nat.cast_nonneg W)

end TFIMCKG
