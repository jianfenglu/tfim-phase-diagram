module

public import TFIMCKG.NewResults.Transfer.Torus
public import TFIMCKG.NewResults.Transfer.Excess

/-!
# Rectangular trace bounds from square defects

I.3 and I.5 (L4581–4587, L4716–4723). Compare three sizes m ≤ h ≤ 2m
on a single mesh. Monotonicity of the log partition per site in each
periodic length replaces the passage to infinite-volume pressure.
-/

@[expose] public noncomputable section
namespace TFIMCKG

/-- Twice the pressure defect E of (I.3) in counting-measure normalization. -/
def squareDefect (K g : ℝ) (M n : ℕ) : ℝ :=
  4 * cylinderLogZ K g K K M n n - cylinderLogZ K g K K M (n+n) (n+n)

variable {K g C : ℝ} {m n h w M : ℕ}

theorem cylinderLogZ_le_of_le (hK : 0 ≤ K) (g Y : ℝ) (M h : ℕ)
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    (m:ℝ) * cylinderLogZ K g K Y M n h ≤ n * cylinderLogZ K g K Y M m h := by
  obtain ⟨S⟩ := exists_cylinderSpectrum hK g Y h M
  rw [cylinderLogZ_eq_log_trace hm, cylinderLogZ_eq_log_trace (hm.trans hmn)]
  exact S.log_trace_le hm hmn

theorem squareLogZ_le_of_le (hK : 0 ≤ K) (g : ℝ) (M : ℕ)
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    (m:ℝ)^2 * cylinderLogZ K g K K M n n ≤ (n:ℝ)^2 * cylinderLogZ K g K K M m m := by
  have h₁ := cylinderLogZ_le_of_le hK g K M n hm hmn
  rw [cylinderLogZ_swap K g K K M m n] at h₁
  have h₂ := cylinderLogZ_le_of_le hK g K M m hm hmn
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg m : (0:ℝ) ≤ m),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem squareDefect_nonneg (hK : 0 ≤ K) (g : ℝ) (M : ℕ) (hn : 1 ≤ n) :
    0 ≤ squareDefect K g M n := by
  have h₁ := squareLogZ_le_of_le hK g M hn (by omega : n ≤ n+n)
  rw [Nat.cast_add] at h₁
  show 0 ≤ 4 * _ - _
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (n:ℝ)^2)
  linarith only [h₁]

theorem cylinderLogZ_twist_le_double (hK : 0 ≤ K) (hg : 0 < g) (M w : ℕ)
    (hh : 1 ≤ h) :
    2 * cylinderLogZ K g K K M w h - cylinderLogZ K g K K M w (h+h) ≤
      seamLoss K g K M w h := by
  have hJ : 0 ≤ graphFKCoupling (V := CylinderVertex w h) M
      (cylinderCoupling (w := w) (h := h) K K K) g :=
    graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK)
  have h₁ := log_twist_le_log_sheetPartition (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    hJ (transverseSwap w h M)
  rw [transverseSwap_coupling, sheetPartition_eq_trace_cylinderTransfer hh,
    ← cylinderLogZ_eq_log_trace (by omega : 1 ≤ h+h),cylinderLogZ_swap K g K K M (h+h) w] at h₁
  change cylinderLogZ K g K (-K) M w h + cylinderLogZ K g K K M w h ≤ _ at h₁
  unfold seamLoss
  linarith only [h₁]

theorem TransferSpectrum.excess_le_seamLoss
    (S : TransferSpectrum (cylinderTransfer K g K h M))
    (hK : 0 ≤ K) (hg : 0 < g) (hw : 1 ≤ w) :
    S.excess w ≤ seamLoss K g K M h w := by
  refine (S.excess_le_doubling hw).trans ?_
  rw [← cylinderLogZ_eq_log_trace hw, ← cylinderLogZ_eq_log_trace (by omega : 1 ≤ w+w),
    cylinderLogZ_swap K g K K M w h, cylinderLogZ_swap K g K K M (w+w) h]
  exact cylinderLogZ_twist_le_double hK hg M h hw

private theorem rectangle_algebra {a b A B D Z t E : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hba : b ≤ a + a) (hc : 0 ≤ C)
    (hZ : a * Z ≤ b * A)
    (hB : b^2 * D ≤ (a+a)^2 * B)
    (hD : 4*A - D ≤ C)
    (ht : B = b * t + E)
    (he : E ≤ C) :
    Z - a*t ≤ 2*C := by
  have hb : 0 < b := ha.trans_le hab
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*a*b)).mp
  linarith only [mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 4*b),hB,
    mul_le_mul_of_nonneg_left hD (sq_nonneg b),
    congrArg (fun z : ℝ => (a+a)^2 * z) ht,
    mul_le_mul_of_nonneg_left he (sq_nonneg (a+a)),
    mul_le_mul_of_nonneg_right hab (by positivity : 0 ≤ 4*a*C),
    mul_le_mul_of_nonneg_right hba (by positivity : 0 ≤ 2*b*C), show 0 ≤ a*b*C by positivity]

/-- Trace control on a rectangle of aspect at most two. Only the square
defect at m and the square twist at h are used. -/
theorem TransferSpectrum.excess_le_of_square
    (S : TransferSpectrum (cylinderTransfer K g K h M))
    (hK : 0 ≤ K) (hg : 0 < g) (hC : 0 ≤ C) (hm : 1 ≤ m) (hmh : m ≤ h)
    (hhm : h ≤ m+m) (hd : squareDefect K g M m ≤ C)
    (ht : seamLoss K g K M h h ≤ C) :
    S.excess m ≤ 2*C := by
  have hh := hm.trans hmh
  have h₁ := cylinderLogZ_le_of_le hK g K M m hm hmh
  rw [cylinderLogZ_swap K g K K M h m] at h₁
  have h₂ := squareLogZ_le_of_le hK g M hh hhm
  rw [Nat.cast_add] at h₂
  have h₃ := S.log_trace hh
  rw [← cylinderLogZ_eq_log_trace hh] at h₃
  have he := rectangle_algebra (by positivity) (by exact_mod_cast hmh) (by exact_mod_cast hhm)
    hC h₁ h₂ hd h₃ ((S.excess_le_seamLoss hK hg hh).trans ht)
  rw [cylinderLogZ_eq_log_trace hm,S.log_trace hm,add_sub_cancel_left] at he
  exact he

theorem seamLoss_eq_diff
    (S : TransferSpectrum (cylinderTransfer K g K h M))
    (P : TransferSpectrum (cylinderTransfer K g (-K) h M)) (hw : 1 ≤ w) :
    seamLoss K g K M w h =
      w * (Real.log S.root - Real.log P.root) + S.excess w - P.excess w := by
  rw [seamLoss, cylinderLogZ_eq_log_trace hw, cylinderLogZ_eq_log_trace hw,
    S.log_trace hw, P.log_trace hw]
  ring

private theorem length_loss {a b c d u v : ℝ} (ha : 0 < a)
    (hab : a ≤ 3 * (a - b)) (hac : a ≤ c) (hc : 0 ≤ C)
    (h : (a - b) * d ≤ 3*C) (hu : u ≤ C) (hv : 0 ≤ v) :
    c * d + u - v ≤ 9*C * (1 + c / a) := by
  have hd : a * d ≤ 9*C := by
    rcases le_total d 0 with hn | hn
    · exact (mul_nonpos_of_nonneg_of_nonpos ha.le hn).trans (by positivity)
    · linarith only [h,mul_le_mul_of_nonneg_right hab hn]
  have hdc : c*d ≤ 9*C*(c/a) := by
    rw [← mul_div_assoc,le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left hd (ha.le.trans hac)]
  linarith only [hdc,hu,hv,hc]

/-- A square controls the transverse sign on longer tori. We compare the
two leading roots through the traces at h and at ⌈h/2⌉. -/
theorem seamLoss_periodic_long (hK : 0 ≤ K) (hg : 0 < g) (hC : 0 ≤ C)
    (hh : 3 ≤ h) (hw : h ≤ w) (hd : squareDefect K g M ((h+1)/2) ≤ C)
    (ht : seamLoss K g K M h h ≤ C) :
    seamLoss K g K M w h ≤ 9*C * (1 + (w:ℝ) / h) := by
  let m := (h+1)/2
  have hm : 1 ≤ m := by omega
  have hmh : m ≤ h := by omega
  obtain ⟨S⟩ := exists_cylinderSpectrum hK g K h M
  obtain ⟨P⟩ := exists_cylinderSpectrum hK g (-K) h M
  have he := S.excess_le_of_square hK hg hC hm hmh (by omega) hd ht
  have h0 := seamLoss_nonneg hK hg hK M m h
  have h1 := (S.excess_antitone hw).trans ((S.excess_le_seamLoss hK hg (hm.trans hmh)).trans ht)
  rw [seamLoss_eq_diff S P hm] at h0
  rw [seamLoss_eq_diff S P (hm.trans hmh)] at ht
  rw [seamLoss_eq_diff S P (hm.trans (hmh.trans hw))]
  have hr : (h : ℝ) ≤ 3 * ((h : ℝ) - (m : ℝ)) := by
    have he' : 3 * (m:ℝ) ≤ 2 * (h:ℝ) := by exact_mod_cast (show 3*m ≤ 2*h by omega)
    linarith only [he']
  exact length_loss (by positivity) hr (by exact_mod_cast hw) hC
    (by linarith only [P.excess_antitone hmh,he,h0,ht,S.excess_nonneg h]) h1 (P.excess_nonneg w)

end TFIMCKG
