module

public import TFIMCKG.NewResults.Transfer.Pressure
public import TFIMCKG.NewResults.Transfer.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite wall bound at bounded aspect

Appendix K.3.3–4, pp. 149–150, L5611–5639. The aligned pressure bound
controls the positive transform at the start of a window inside the strip.
The finite window estimate finds a signed moment bounded away from zero.
Monotonicity of the wall cost transfers this estimate to the full width.
-/

public section

namespace TFIMCKG

/-- Starting at width `⌊h / (2B)⌋` leaves a window of length at least `h / (2B)`. -/
private theorem exists_aspect_width {B h w : ℕ} (hB : 1 ≤ B) (hh : 4 * B ≤ h)
    (hw : h ≤ B * w) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ h ∧ j ≤ w ∧ h ≤ 4 * B * j ∧ h ≤ 2 * B * (w - j) := by
  let j := h / (2 * B)
  have hp : 0 < 2 * B := by omega
  have hj : 1 ≤ j := Nat.div_pos (by omega) hp
  have hjh : 2 * (B * j) ≤ h := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  refine ⟨j, hj, Nat.div_le_self _ _, Nat.le_of_mul_le_mul_left (by omega) hB, ?_, ?_⟩
  · calc
      h ≤ 2 * B * (j + 1) := (Nat.lt_mul_div_succ h hp).le
      _ ≤ 2 * B * (j + j) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * B * j := by ring
  · rw [Nat.mul_sub, Nat.mul_assoc, Nat.mul_assoc]
    omega

/-- At the starting width the pressure term costs at most `4 * B * P`, and
the finite-height error costs at most `2 * C`. -/
private theorem aspect_log_le {B h j : ℕ} {C P X z : ℝ}
    (hh : 0 < h) (hjh : j ≤ h) (hhj : h ≤ 4 * B * j) (hC : 0 ≤ C)
    (hz : 0 ≤ z) (hP : (j : ℝ) * z ≤ P)
    (he : |X - h * z| ≤ C * (1 + (j : ℝ) / h)) :
    X ≤ 4 * B * P + 2 * C := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hd : (j : ℝ) / h ≤ 1 := (div_le_one hh').mpr (by exact_mod_cast hjh)
  have hprice : (h : ℝ) * z ≤ 4 * B * P := by
    calc
      _ ≤ 4 * B * j * z := mul_le_mul_of_nonneg_right (by exact_mod_cast hhj) hz
      _ = 4 * B * (j * z) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
  calc
    X ≤ C * (1 + (j : ℝ) / h) + h * z := sub_le_iff_le_add.mp (abs_sub_le_iff.mp he).1
    _ ≤ C * (1 + 1) + 4 * B * P :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hC) hprice
    _ = _ := by ring

/-- Finite scalar form of the periodic upper bound in (K.5). For every
integer aspect parameter `B ≥ 1` the bound is uniform in the cutoff, the wall
costs, the pressures, and the finite spectral representations. At each
height the same representation must cover every width through `L`. -/
theorem exists_aspect_wall_bound_of_inputs (K C q T : ℝ) (H : ℕ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hq₀ : 0 ≤ q) (hq : q < 1) (hT : 0 ≤ T)
    (B : ℕ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (L : ℕ) (F : ℕ → ℕ → ℝ) (ξ : ℕ → ℝ),
      (∀ w : ℕ, 1 ≤ w → w ≤ L → 0 ≤ ξ w ∧ ξ w ≤ K) →
      (∀ h : ℕ, 3 ≤ h → H ≤ h → h ≤ L →
        ∃ (ι : Type) (_ : Fintype ι) (x u v : ι → ℝ) (Ξ : ℕ → ℝ),
          (∀ i, 0 ≤ x i ∧ x i ≤ 1 ∧ x i ^ h ≤ q) ∧ (∑ i, x i ^ h) ≤ T ∧
          (∀ i, |v i| ≤ u i) ∧
          (∀ n ≥ 1, 0 < columnTransform x v n ∧
            columnTransform x v n ≤ 1 / columnTransform x u n) ∧
          ∀ w : ℕ, 1 ≤ w → w ≤ L →
            Real.log (columnTransform x u (w + 1)) ≤ Ξ w ∧
            2 * Ξ w ≤ Real.log (columnTransform x u (w + 1)) -
              Real.log (columnTransform x v (w + 1)) ∧
            |Ξ w - h * ξ w| ≤ C * (1 + (w : ℝ) / h) ∧
            F w h = Real.log (columnTransform x u (w + 1)) -
              Real.log (columnTransform x v (w + 1))) →
      (∀ h : ℕ, 3 ≤ h → h ≤ L → ∀ j w : ℕ, 1 ≤ j → j ≤ w → w ≤ L → F w h ≤ F j h) →
      (∀ h : ℕ, 3 ≤ h → h ≤ L → ∀ w : ℕ, 1 ≤ w → w ≤ L → F w h ≤ 2 * K * h) →
      ∀ h : ℕ, 3 ≤ h → h ≤ L → ∀ w : ℕ, 1 ≤ w → w ≤ L → h ≤ B * w → F w h ≤ D := by
  obtain ⟨P, hP, hpressure⟩ := exists_aligned_pressure_bound_of_inputs K C q T H hK hC hq₀ hq hT
  let M : ℝ := 4 * B * P + 2 * C
  have hM : 0 ≤ M := by
    have hP₀ := zero_le_one.trans hP
    unfold M
    positivity
  obtain ⟨ε, hε, H', hwindow⟩ := exists_le_abs_columnTransform_in_window q (Real.exp M)
    hq₀ hq (Real.one_le_exp hM) (2 * B) (by omega)
  let N := max (max H (4 * B)) H'
  refine ⟨max (2 * K * N) (M - Real.log ε), le_max_of_le_left (by positivity), ?_⟩
  intro L F ξ hξ hspec hmono hcap h hh hhL w hw hwL hwB
  by_cases hlarge : N ≤ h
  · refine le_max_of_le_right ?_
    obtain ⟨hthreshold, hcut⟩ := max_le_iff.mp hlarge
    obtain ⟨hH, hsize⟩ := max_le_iff.mp hthreshold
    obtain ⟨j, hj, hjh, hjw, hhj, hlen⟩ := exists_aspect_width hB hsize hwB
    have hjL := hjw.trans hwL
    have hrecord : (j : ℝ) * ξ j ≤ P := by
      refine hpressure L ξ hξ ?_ j hj hjL
      intro t ht htH htL
      obtain ⟨ι, inst, x, u, v, Ξ, hx, htr, hv, hb, hΞ⟩ := hspec t ht htH htL
      refine ⟨ι, inst, x, u, v, Ξ, hx, htr, hv, hb, ?_⟩
      intro i hi hiL
      obtain ⟨ha, hupper, he, _⟩ := hΞ i hi hiL
      exact ⟨ha, hupper, he⟩
    obtain ⟨ι, inst, x, u, v, Ξ, hx, _, hv, hb, hΞ⟩ := hspec h hh hH hhL
    have hx' (i : ι) : 0 ≤ x i ∧ x i ≤ 1 := ⟨(hx i).1, (hx i).2.1⟩
    have hu (i : ι) := (abs_nonneg _).trans (hv i)
    have ha (n : ℕ) := zero_lt_one.trans_le (one_le_columnTransform (fun i => (hx i).1) hu n)
    obtain ⟨hlog, _, he, _⟩ := hΞ j hj hjL
    have hstart : Real.log (columnTransform x u (j + 1)) ≤ M :=
      hlog.trans (aspect_log_le (by omega) hjh hhj hC (hξ j hj hjL).1 hrecord he)
    obtain ⟨k, hk, hkε⟩ := hwindow h (w - j) (j + 1) hcut hlen ι x u v hx'
      (fun i => (hx i).2.2) hv ((Real.log_le_iff_le_exp (ha _)).mp hstart)
    have hjk : j + k ≤ w := by omega
    have hjk₁ : 1 ≤ j + k := by omega
    rw [show j + 1 + k = j + k + 1 by omega, abs_of_pos (hb _ (by omega)).1] at hkε
    refine (hmono h hh hhL (j + k) w hjk₁ hjk hwL).trans ?_
    rw [(hΞ _ hjk₁ (hjk.trans hwL)).2.2.2]
    exact sub_le_sub ((Real.log_le_log (ha _) (columnTransform_antitone hx' hu
      (by omega : j + 1 ≤ j + k + 1))).trans hstart) (Real.log_le_log hε hkε)
  · exact le_max_of_le_left ((hcap h hh hhL w hw hwL).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hlarge)) (by positivity)))

end TFIMCKG
