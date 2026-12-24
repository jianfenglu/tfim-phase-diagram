module

public import TFIMCKG.NewResults.Surface.Physical
import TFIMCKG.NewResults.Thermal.Defect
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Bulk pressure from thermal squares and fixed-height cylinders

Appendix I.5.4 and I.7.2, pp. 114 and 117, L4716–4723 and L4792–4794.
The pressure per site on a long periodic cylinder decreases with its
height. Rotation identifies its limit with the limit along squares.
Iterating the bounded square defect then gives a uniform bound for the
square error and the inverse-height bound for the periodic correction.
-/

public section
namespace TFIMCKG
open Filter Topology

variable {K g Y : ℝ}

/-- Nonleading log mass is nonincreasing in the length after the time limit. -/
theorem thermalCylinderLogZ_excess_antitoneOn (hK : 0 ≤ K) (hg : 0 < g) {p : ℝ} {h : ℕ}
    (hp : Tendsto (fun n : ℕ => thermalCylinderLogZ K g K Y n h / n) atTop (𝓝 p)) :
    AntitoneOn (fun n : ℕ => thermalCylinderLogZ K g K Y n h - n * p) (Set.Ici 1) := by
  intro m hm n hn hmn
  let S (M : ℕ) := cylinderSpectrumOf hK g Y M h
  exact le_of_tendsto_of_tendsto' (thermalCylinderLogZ_excess_tendsto hK hg hp hn S)
    (thermalCylinderLogZ_excess_tendsto hK hg hp hm S) fun M => (S M).excess_antitone hmn

private theorem periodic_rate_limit (hK : 0 ≤ K) (hg : 0 < g) {q : ℕ → ℝ}
    (hq : ∀ h : ℕ, Tendsto (fun W : ℕ => thermalCylinderLogZ K g K K W h / W)
      atTop (𝓝 (q h))) :
    ∃ P : ℝ, Tendsto (fun h : ℕ => q h / h) atTop (𝓝 P) ∧
      (∀ h : ℕ, 1 ≤ h → h * P ≤ q h) ∧ AntitoneOn (fun h : ℕ => q h - h * P) (Set.Ici 1) := by
  let r (h : ℕ) := q h / h
  have hmono : AntitoneOn r (Set.Ici 1) := by
    intro m hm n hn hmn
    refine le_of_tendsto_of_tendsto' ((hq n).div_const (n : ℝ)) ((hq m).div_const (m : ℝ))
      fun W => ?_
    rw [div_right_comm, div_right_comm _ (W : ℝ) (m : ℝ),
      thermalCylinderLogZ_swap K g K K hg.le W n, thermalCylinderLogZ_swap K g K K hg.le W m]
    exact div_le_div_of_nonneg_right (thermalCylinderLogZ_div_antitoneOn hK hg K W hm hn hmn)
      (Nat.cast_nonneg W)
  -- The increment from one to two is below the growth rate at any fixed width.
  have hb : BddBelow (r '' Set.Ici 1) := by
    refine ⟨q 2 - q 1, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    change 1 ≤ n at hn
    refine le_of_tendsto_of_tendsto' ((hq 2).sub (hq 1)) ((hq n).div_const (n : ℝ))
      fun W => ?_
    rw [← sub_div, div_right_comm, thermalCylinderLogZ_swap K g K K hg.le W n,
      thermalCylinderLogZ_swap K g K K hg.le W 2, thermalCylinderLogZ_swap K g K K hg.le W 1]
    refine div_le_div_of_nonneg_right (le_trans ?_ ((le_div_iff₀' (by positivity :
      (0 : ℝ) < n)).mpr (mul_limit_le_thermalCylinderLogZ hK hg (hq W) hn))) (Nat.cast_nonneg W)
    have h := thermalCylinderLogZ_excess_antitoneOn hK hg (hq W)
      (show 1 ∈ Set.Ici (1 : ℕ) from Set.self_mem_Ici)
      (show 2 ∈ Set.Ici (1 : ℕ) by decide) (by decide)
    norm_num at h
    linarith only [h]
  let P := sInf (r '' Set.Ici 1)
  have hP : Tendsto r atTop (𝓝 P) :=
    Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici hmono hb
  refine ⟨P, hP, fun h hh => (le_div_iff₀' (by positivity : (0 : ℝ) < h)).mp
    (csInf_le hb ⟨h, hh, rfl⟩), ?_⟩
  intro m hm n hn hmn
  refine le_of_tendsto_of_tendsto' ((hq n).sub (hP.const_mul (n : ℝ)))
    ((hq m).sub (hP.const_mul (m : ℝ))) fun W => ?_
  dsimp only [r]
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← sub_div,
    thermalCylinderLogZ_swap K g K K hg.le W n, thermalCylinderLogZ_swap K g K K hg.le W m]
  exact div_le_div_of_nonneg_right (thermalCylinderLogZ_excess_antitoneOn hK hg (hq W) hm hn hmn)
    (Nat.cast_nonneg W)

private theorem periodic_square_limit (hK : 0 ≤ K) (hg : 0 < g) {q : ℕ → ℝ} {P : ℝ}
    (hq : ∀ h : ℕ, Tendsto (fun W : ℕ => thermalCylinderLogZ K g K K W h / W)
      atTop (𝓝 (q h)))
    (hP : Tendsto (fun h : ℕ => q h / h) atTop (𝓝 P)) :
    Tendsto (fun n : ℕ => thermalCylinderLogZ K g K K n n / (n : ℝ)^2) atTop (𝓝 P) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [hP.eventually_const_lt ha, eventually_ge_atTop 1] with n hna hn
    rw [sq, ← div_div]
    exact hna.trans_le (div_le_div_of_nonneg_right ((le_div_iff₀' (by positivity :
      (0 : ℝ) < n)).mpr (mul_limit_le_thermalCylinderLogZ hK hg (hq n) hn)) (Nat.cast_nonneg n))
  obtain ⟨h, hh, hhb⟩ := ((eventually_ge_atTop 1).and (hP.eventually_lt_const hb)).exists
  filter_upwards [((hq h).div_const (h : ℝ)).eventually_lt_const hhb, eventually_ge_atTop h]
    with n hnb hn
  have hu := thermalCylinderLogZ_div_antitoneOn hK hg K n
    (show h ∈ Set.Ici 1 from hh) (show n ∈ Set.Ici 1 from hh.trans hn) hn
  dsimp only at hu
  rw [thermalCylinderLogZ_swap K g K K hg.le h n] at hu
  rw [sq, ← div_div]
  rw [div_right_comm] at hnb
  exact (div_le_div_of_nonneg_right hu (Nat.cast_nonneg n)).trans_lt hnb

-- After subtracting C, the pressure per site increases along doublings.
private theorem square_error_le {Z : ℕ → ℝ} {P C : ℝ}
    (hl : Tendsto (fun n : ℕ => Z n / (n : ℝ)^2) atTop (𝓝 P))
    (hC : 0 ≤ C) (hd : ∀ n : ℕ, 1 ≤ n → 4 * Z n - Z (n+n) ≤ C)
    {h : ℕ} (hh : 1 ≤ h) : Z h - (h : ℝ)^2 * P ≤ C := by
  let u (n : ℕ) := (Z n - C) / (n : ℝ)^2
  have hs (n : ℕ) (hn : 1 ≤ n) : u n ≤ u (n+n) := by
    dsimp only [u]
    rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_add]
    have he : 4 * (Z n - C) ≤ Z (n+n) - C := by linarith only [hd n hn, hC]
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (n : ℝ))]
  have hz : Tendsto (fun n : ℕ => C / (n : ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hu : Tendsto u atTop (𝓝 P) := by
    simpa only [u, sub_div, sub_zero] using hl.sub hz
  have hf : ∃ᶠ n in atTop, u h ≤ u n := by
    apply frequently_atTop'.mpr
    intro a
    induction a with
    | zero => exact ⟨h, hh, le_rfl⟩
    | succ a ih =>
      obtain ⟨n, hn, he⟩ := ih
      exact ⟨n+n, by omega, he.trans (hs n (by omega))⟩
  have he := (div_le_iff₀' (by positivity : 0 < (h : ℝ)^2)).mp
    (ge_of_tendsto_of_frequently hu hf)
  linarith only [he]

/-- The same bulk pressure is obtained from squares and from increasing the
height of the infinite periodic cylinder. Both finite-size errors are bounded. -/
theorem thermalCylinderLogZ_periodic_bulk (hK : 0 ≤ K) (hg : 0 < g) :
    ∃ (q : ℕ → ℝ) (P C : ℝ), (∀ h : ℕ,
      Tendsto (fun W : ℕ => thermalCylinderLogZ K g K K W h / W) atTop (𝓝 (q h))) ∧
      Tendsto (fun n : ℕ => thermalCylinderLogZ K g K K n n / (n : ℝ)^2) atTop (𝓝 P) ∧
      Tendsto (fun h : ℕ => q h / h) atTop (𝓝 P) ∧
      AntitoneOn (fun h : ℕ => q h - h * P) (Set.Ici 1) ∧ 0 < C ∧
      ∀ h : ℕ, 1 ≤ h → q h - h * P ∈ Set.Icc 0 (C / h) ∧
        thermalCylinderLogZ K g K K h h - (h : ℝ)^2 * P ∈ Set.Icc 0 C := by
  obtain ⟨q, hq, hl, _⟩ := thermalCylinderLogZ_div_limit hK hg K
  obtain ⟨P, hP, hqP, hf⟩ := periodic_rate_limit hK hg hq
  have hs := periodic_square_limit hK hg hq hP
  obtain ⟨D, hD, hd⟩ := exists_uniform_thermalSquareDefect hg.le
  refine ⟨q, P, D + 1, hq, hs, hP, hf, by positivity, fun h hh => ?_⟩
  have he := square_error_le hs hD (fun n hn => (hd g hg.le le_rfl K hK n hn).2) hh
  have hz := mul_le_mul_of_nonneg_left (hqP h hh) (Nat.cast_nonneg h)
  refine ⟨⟨sub_nonneg.mpr (hqP h hh), ?_⟩, ⟨?_, he.trans (lt_add_one _).le⟩⟩
  · rw [le_div_iff₀' (by positivity)]
    linarith only [he, hl h h hh]
  · rw [sq, mul_assoc]
    exact sub_nonneg.mpr (hz.trans (hl h h hh))

end TFIMCKG
