module

public import TFIMCKG.NewResults.Transfer.Square
public import TFIMCKG.NewResults.Transfer.Slopes
public import TFIMCKG.NewResults.Transfer.Extend

/-!
# A finite set of periodic partition estimates sufficient for K8

A single good cover length, at most B times the strip height, suffices
at each height. This gives a uniform bound on the normalized modes
without matching labels across meshes. The square estimates supply
both the trace control and the approximation of the interactions.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open Filter

/-- Negative log ratio of the unsigned height double cover. -/
def coverLoss (K g : ℝ) (M w h : ℕ) :=
  2 * cylinderLogZ K g K K M w h - cylinderLogZ K g K K M w (h+h)

def SquareEstimates (K g : ℝ) (M L : ℕ) (C : ℝ) : Prop :=
  ∀ h, 3 ≤ h → h ≤ L → squareDefect K g M h ≤ C ∧ seamLoss K g K M h h ≤ C

/-- One length in the allowed range with unsigned cover ratio at least 2/3. -/
def GoodCover (K g : ℝ) (M h B : ℕ) : Prop :=
  ∃ n, 1 ≤ n ∧ n ≤ h * B ∧ coverLoss K g M h n ≤ Real.log (3/2)

variable {K g C : ℝ} {h L M B H : ℕ}

theorem TransferSpectrum.excess_le_coverLoss
    (S : TransferSpectrum (cylinderTransfer K g K h M)) {n : ℕ} (hn : 1 ≤ n) :
    S.excess n ≤ coverLoss K g M h n := by
  refine (S.excess_le_doubling hn).trans_eq ?_
  rw [← cylinderLogZ_eq_log_trace hn, ← cylinderLogZ_eq_log_trace (by omega : 1 ≤ n+n),
    cylinderLogZ_swap K g K K M n h, cylinderLogZ_swap K g K K M (n+n) h]
  rfl

theorem GoodCover.modes (hK : 0 ≤ K) (hg : 0 < g) (hh : 1 ≤ h)
    (hB : 1 ≤ B) (hs : seamLoss K g K M h h ≤ C) (hc : GoodCover K g M h B) :
    PeriodicModes K g M h (1 - 1 / (2 * B)) (Real.exp C) := by
  obtain ⟨n,hn,hb,hd⟩ := hc
  obtain ⟨S⟩ := exists_cylinderSpectrum hK g K h M
  have hm (n : ℕ) : Real.exp (S.excess n) = 1 + ∑ i, S.ratio i ^ n :=
    Real.exp_log (add_pos_of_pos_of_nonneg zero_lt_one (S.mass_nonneg n))
  have ha := Real.exp_le_exp.mpr ((S.excess_le_seamLoss hK hg hh).trans hs)
  have he := Real.exp_le_exp.mpr ((S.excess_le_coverLoss hn).trans hd)
  rw [hm] at ha
  rw [hm, Real.exp_log (by norm_num : (0:ℝ) < 3/2)] at he
  refine ⟨S, fun i => ?_, by linarith only [ha]⟩
  have hi := Finset.single_le_sum (f := fun j => S.ratio j ^ n)
    (fun j _ => pow_nonneg (S.ratio_mem j).1 n) (Finset.mem_univ i)
  have hpn := pow_le_pow_of_le_one (S.ratio_mem i).1 (S.ratio_mem i).2.le hb
  rw [pow_mul] at hpn
  have hh' := one_add_mul_sub_le_pow ((neg_nonpos.mpr zero_le_one).trans
    (pow_nonneg (S.ratio_mem i).1 h)) B
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith only [hh',hpn,hi,he]

theorem SquareEstimates.slopes (hK : 0 ≤ K) (hg : 0 < g)
    (hC : 0 ≤ C) (hH : 6 ≤ H) (hs : SquareEstimates K g M L C) :
    StripSlopes K g M L H (2 * (9*C)) := by
  apply stripSlopes_of_seamLoss hK hg
  intro h hh hHh hhL w _ _
  have ht := (hs h hh hhL).2
  rcases le_total w h with hw | hw
  · refine ((seamLoss_free_mono hK hg M h hw).trans
      ((seamLoss_free_le hK hg M h h).trans ht)).trans ?_
    have hz : 0 ≤ 9*C*((w:ℝ)/h) := by positivity
    linarith only [hz,hC]
  · exact (seamLoss_free_le hK hg M w h).trans (seamLoss_periodic_long hK hg hC hh hw
      (hs _ (by omega : 3 ≤ (h+1)/2) (by omega)).1 ht)

theorem rod_polynomial_gap_of_square_and_cover_of_inputs
    (hDSS : DisorderedStandardFiniteDSSSingleSite) (hK : 0 ≤ K) (hg : 0 < g)
    (hp : ∃ (C : ℝ) (B H : ℕ), 0 ≤ C ∧ 1 ≤ B ∧ ∀ L : ℕ, ∃ᶠ t in atTop,
      SquareEstimates K g (rodGridIndex t) L C ∧
      ∀ h, H ≤ h → h ≤ L → GoodCover K g (rodGridIndex t) h B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg := by
  obtain ⟨C,B,H,hC,hB,hp⟩ := hp
  have hq₀ : 0 ≤ 1 - 1 / (2 * (B:ℝ)) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith only [show (1:ℝ) ≤ B by exact_mod_cast hB]
  have hq : 1 - 1 / (2 * (B:ℝ)) < 1 := sub_lt_self _ (by positivity)
  obtain ⟨D,hD,hstrip⟩ := exists_stripWallBound_of_inputs hK hg
    (by positivity : 0 ≤ 2*(9*C)) hq₀ hq (Real.exp_pos C).le (max 6 H)
  apply rod_polynomial_gap_of_strip_walls_of_inputs hDSS hK hg
  refine ⟨D,hD,fun L => (hp L).mono ?_⟩
  rintro t ⟨hs,hc⟩
  refine hstrip L (rodGridIndex t) (hs.slopes hK hg hC (le_max_left _ _)) ?_
  exact fun h hh hH hhL => (hc h (by omega) hhL).modes hK hg (by omega) hB (hs h hh hhL).2

end TFIMCKG
