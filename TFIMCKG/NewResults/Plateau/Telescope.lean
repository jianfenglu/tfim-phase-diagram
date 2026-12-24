module

public import TFIMCKG.NewResults.Plateau.Convex

/-!
# The pressure telescope on a fixed mesh

Appendix I.7.2, p. 117, L4792–4803. Rotation gives a recurrence for the
square logarithmic excess. Over finitely many doublings the excess terms
telescope and the remaining loss is bounded using the first pressure drop.
The initial height determines the finite set of mesh requirements.
-/

public noncomputable section
namespace TFIMCKG

open Filter

variable {K g : ℝ} {M h : ℕ}

/-- Two orientations of the same rectangle identify the pressure loss. -/
theorem pressureDrop_eq_excess_sub (hK : 0 ≤ K) (g : ℝ) (M : ℕ) (hh : 1 ≤ h) :
    h * pressureDrop hK g M h =
      (cylinderSpectrumOf hK g K M (h+h)).excess h -
        (cylinderSpectrumOf hK g K M h).excess (h+h) := by
  have he := cylinderLogZ_swap K g K K M h (h+h)
  rw [cylinderLogZ_eq_rate hK g M (h+h) hh,
    cylinderLogZ_eq_rate hK g M h (by omega : 1 ≤ h+h),Nat.cast_add] at he
  unfold pressureDrop
  linarith only [he]

/-- One step of the telescope uses monotonicity at the doubled height. -/
theorem traceDrop_le_excess_sub (hK : 0 ≤ K) (g : ℝ) (M : ℕ) (hh : 1 ≤ h) :
    let S := cylinderSpectrumOf hK g K M h
    let T := cylinderSpectrumOf hK g K M (h+h)
    S.excess h - S.excess (h+h) ≤
      S.excess h - T.excess (h+h) + h * pressureDrop hK g M h := by
  dsimp only
  rw [pressureDrop_eq_excess_sub hK g M hh]
  linarith only [(cylinderSpectrumOf hK g K M (h+h)).excess_antitone (by omega : h ≤ h+h)]

theorem TraceDropBound.telescope (hK : 0 ≤ K) {a : ℝ} (hd : TraceDropBound hK g a)
    (j h : ℕ) (hh : 3 ≤ h) :
    ∀ᶠ M in atTop, j * a ≤ (cylinderSpectrumOf hK g K M h).excess h +
      ((2:ℝ)^j - 1) * (h * pressureDrop hK g M h) := by
  induction j generalizing h with
  | zero =>
    exact Eventually.of_forall fun M => by
      simpa using (cylinderSpectrumOf hK g K M h).excess_nonneg h
  | succ j ih =>
    filter_upwards [hd h hh,ih (h+h) (by omega)] with M h₁ h₂
    have he := h₁.trans (traceDrop_le_excess_sub hK g M (by omega : 1 ≤ h))
    have hmul := mul_le_mul_of_nonneg_left (pressureDrop_double_le hK g M h)
      (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)))
        (Nat.cast_nonneg (h+h) : (0:ℝ) ≤ ↑(h+h)))
    rw [Nat.cast_add] at h₂ hmul
    rw [Nat.cast_succ,pow_succ]
    linarith only [he,h₂,hmul]

theorem squareDefect_eq_pressureDrop (hK : 0 ≤ K) (g : ℝ) (M : ℕ) (hh : 1 ≤ h) :
    squareDefect K g M h = 2 * (h * pressureDrop hK g M h) +
      4 * (cylinderSpectrumOf hK g K M h).excess h -
        (cylinderSpectrumOf hK g K M (h+h)).excess (h+h) := by
  rw [squareDefect,cylinderLogZ_eq_rate hK g M h hh,
    cylinderLogZ_eq_rate hK g M (h+h) (by omega : 1 ≤ h+h),Nat.cast_add,pressureDrop]
  ring

theorem pressureDrop_upper (hK : 0 ≤ K) (hg : 0 < g) (hh : 1 ≤ h)
    {C : ℝ} (hd : squareDefect K g M h ≤ C)
    (ht : seamLoss K g K M (h+h) (h+h) ≤ C) :
    h * pressureDrop hK g M h ≤ C := by
  have he := ((cylinderSpectrumOf hK g K M (h+h)).excess_le_seamLoss hK hg
    (by omega : 1 ≤ h+h)).trans ht
  rw [squareDefect_eq_pressureDrop hK g M hh] at hd
  linarith only [hd,he,(cylinderSpectrumOf hK g K M h).excess_nonneg h]

/-- Positive trace drop and square bounds give uniform constants for
the pressure loss multiplied by the transverse height. -/
theorem exists_pressureDrop_bounds (hK : 0 ≤ K) (hg : 0 < g) {a C : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hd : TraceDropBound hK g a)
    (hs : ∀ L, ∀ᶠ M in atTop, SquareEstimates K g M L C) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ h : ℕ, 3 ≤ h → ∀ᶠ M in atTop,
      c ≤ h * pressureDrop hK g M h ∧ h * pressureDrop hK g M h ≤ A := by
  obtain ⟨j,hj⟩ := exists_nat_gt (C / a)
  have hn := sub_pos.mpr ((div_lt_iff₀ ha).mp hj)
  refine ⟨(j*a-C) / 2^j, C, div_pos hn (by positivity), hC, fun h hh => ?_⟩
  filter_upwards [hd.telescope hK j h hh, hs (h+h)] with M ht hM
  obtain ⟨hd',hs'⟩ := hM h hh (by omega)
  refine ⟨?_,pressureDrop_upper hK hg (by omega) hd' (hM (h+h) (by omega) le_rfl).2⟩
  have he := ((cylinderSpectrumOf hK g K M h).excess_le_seamLoss hK hg
    (by omega : 1 ≤ h)).trans hs'
  rw [div_le_iff₀ (by positivity)]
  linarith only [ht,he,mul_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h)
    (pressureDrop_nonneg hK g M h)]

end TFIMCKG
