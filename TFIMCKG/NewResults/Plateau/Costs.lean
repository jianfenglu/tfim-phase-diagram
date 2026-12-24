module

public import TFIMCKG.NewResults.Plateau.Suppress

/-!
# Relative costs on large integer aspect ratios

Appendix J.9.5, p. 143, L5444–5453, especially (J.44). A discrete
convexity estimate at two heights compares the longitudinal sign with
the transverse cover at both lengths. The mesh threshold may depend
on both the height and the aspect ratio.
-/

public section
namespace TFIMCKG

open Filter

/-- For a nondecreasing convex sequence, a bound on the doubling
defect at `m` gives a lower bound on the slope from `2m` onwards. -/
private theorem convex_growth {c v : ℝ} {m k : ℕ} (hm : 1 ≤ m) (hk : m+m ≤ k)
    (hv : v * m = c / 2) (F : ℕ → ℝ)
    (mono : MonotoneOn F (Set.Ici 1))
    (slope : MonotoneOn (fun i : ℕ => F (i+1) - F i) (Set.Ici 1))
    (hc : c ≤ F 1) (hd : 2 * F m - F (m+m) ≤ c / 2) :
    v * k ≤ F k := by
  have h₁ : (1 : ℕ) ∈ Set.Ici 1 := le_refl 1
  have h₂ : 1 ≤ m+m := hm.trans (Nat.le_add_right m m)
  have hm' : c ≤ F m := hc.trans (mono h₁ hm hm)
  have ha : F (m+m) - F m ≤ m * (F (m+m+1) - F (m+m)) := by
    have h := Finset.sum_le_card_nsmul (Finset.Ico m (m+m))
      (fun i => F (i+1) - F i) (F (m+m+1) - F (m+m)) (by
        intro i hi
        obtain ⟨hmin, hmax⟩ := Finset.mem_Ico.mp hi
        exact slope (hm.trans hmin) h₂ hmax.le)
    rwa [Finset.sum_Ico_sub F (Nat.le_add_right m m), Nat.card_Ico,
      Nat.add_sub_cancel_left, nsmul_eq_mul] at h
  have hstep : v ≤ F (m+m+1) - F (m+m) := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < m)).mp
    linarith only [hv, ha, hd, hm']
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.cast_add]
    linarith only [hm', hv, mono hm h₂ (Nat.le_add_right m m)]
  | succ k hk ih =>
    have hs : v ≤ F (k+1) - F k :=
      hstep.trans (slope h₂ (h₂.trans hk) hk)
    rw [Nat.cast_succ]
    linarith only [ih, hs]

variable {K g c v C : ℝ} {M h n m k : ℕ}

/-- Multiply by the height after subtracting the linear function
whose slope agrees with that from height `h` to `2h`. -/
private noncomputable def shiftedRate (hK : 0 ≤ K) (g : ℝ) (M h i : ℕ) : ℝ :=
  (h : ℝ) * cylinderRate hK g M (h*i) +
    h * (i : ℝ) * (pressureDrop hK g M h - cylinderRate hK g M h)

/-- Subtracting a linear function preserves convexity and the doubling
defect. Equal first and second values imply the sequence is nondecreasing. -/
private theorem shiftedRate_properties (hK : 0 ≤ K) (g : ℝ) (M : ℕ) (hh : 1 ≤ h) :
    let F := shiftedRate hK g M h
    MonotoneOn F (Set.Ici 1) ∧
    MonotoneOn (fun i : ℕ => F (i+1) - F i) (Set.Ici 1) ∧
    F 1 = h * pressureDrop hK g M h ∧
    ∀ i, 2 * F i - F (i+i) = h * pressureDrop hK g M (h*i) := by
  intro F
  have slope : MonotoneOn (fun i : ℕ => F (i+1) - F i) (Set.Ici 1) := by
    refine monotoneOn_nat_Ici_of_le_succ fun i hi => ?_
    have he : h*i + h*(i+1+1) = h*(i+1) + h*(i+1) := by ring
    have hz := cylinderRate_midpoint hK g M (Nat.mul_pos hh hi) (Nat.mul_pos hh (Nat.succ_pos i))
      (Nat.mul_pos hh (Nat.succ_pos (i+1))) he
    simp only [F, shiftedRate, Nat.cast_add, Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have defect (i : ℕ) : 2 * F i - F (i+i) = h * pressureDrop hK g M (h*i) := by
    simp only [F, shiftedRate, pressureDrop, Nat.mul_add, Nat.cast_add]
    ring
  have h₁ : F 1 = h * pressureDrop hK g M h := by
    simp only [F, shiftedRate, Nat.mul_one, Nat.cast_one]
    ring
  have he : F 1 = F 2 := by
    have h₂ := defect 1
    rw [Nat.mul_one, one_add_one_eq_two] at h₂
    linarith only [h₁, h₂]
  refine ⟨?_, slope, h₁, defect⟩
  refine monotoneOn_nat_Ici_of_le_succ fun i hi => ?_
  have ht := slope (show (1 : ℕ) ≤ 1 from le_rfl) hi hi
  change F 2 - F 1 ≤ F (i+1) - F i at ht
  rwa [he, sub_self, sub_nonneg] at ht

private theorem rate_difference (hK : 0 ≤ K) (hh : 1 ≤ h) (hm : 1 ≤ m) (hk : m+m ≤ k)
    (hv : v * m = c / 2)
    (hc : c ≤ h * pressureDrop hK g M h)
    (hd : h * pressureDrop hK g M (h*m) ≤ c / 2) :
    let n := h*k
    n * cylinderRate hK g M h - h * cylinderRate hK g M n ≤
      n * pressureDrop hK g M h - v * k := by
  obtain ⟨mono, slope, h₁, defect⟩ := shiftedRate_properties hK g M hh
  have hF := convex_growth hm hk hv _ mono slope (hc.trans_eq h₁.symm) ((defect m).trans_le hd)
  dsimp only [shiftedRate] at hF
  dsimp only
  rw [Nat.cast_mul]
  linarith only [hF]

/-- At aspect at least two, the unsigned remainder at length `n-h`
is bounded by the rectangle estimate. Comparing the sign at that
length and at `n` bounds the signed root cost for exactly `h` steps. -/
private theorem signed_rate_cost (hK : 0 ≤ K) (hg : 0 < g) (hC : 0 ≤ C)
    (hh : 3 ≤ h) (hn : h+h ≤ n) (hs : SquareEstimates K g M n C)
    (P : TransferSpectrum (cylinderTransfer K g (-K) n M)) :
    h * (cylinderRate hK g M n - Real.log P.root) ≤ 3*C := by
  let S := cylinderSpectrumOf hK g K M n
  have ht := (hs n (by omega) le_rfl).2
  have hm : 1 ≤ n-h := by omega
  have he := S.excess_le_of_square hK hg hC hm (Nat.sub_le _ _) (by omega)
    (hs (n-h) (by omega) (Nat.sub_le _ _)).1 ht
  have hl := seamLoss_nonneg hK hg hK M (n-h) n
  rw [seamLoss_eq_diff S P hm, Nat.cast_sub (by omega : h ≤ n)] at hl
  rw [seamLoss_eq_diff S P (by omega : 1 ≤ n)] at ht
  change h * (Real.log S.root - Real.log P.root) ≤ 3*C
  linarith only [he, hl, ht, S.excess_nonneg n, P.excess_antitone (Nat.sub_le n h)]

/-- Rotate the unsigned partition and use the signed rate at height `n`. -/
private theorem sign_cost_le (hK : 0 ≤ K) (hg : 0 < g) (hC : 0 ≤ C)
    (hh : 3 ≤ h) (hn : h+h ≤ n) (hs : SquareEstimates K g M n C) :
    seamLoss K g K M h n ≤
      n * cylinderRate hK g M h - h * cylinderRate hK g M n + 4*C := by
  let P := cylinderSpectrumOf hK g (-K) M n
  let S := cylinderSpectrumOf hK g K M h
  have he := (S.excess_antitone (by omega : h ≤ n)).trans
    ((S.excess_le_seamLoss hK hg (by omega : 1 ≤ h)).trans (hs h (by omega) (by omega)).2)
  rw [seamLoss, cylinderLogZ_swap K g K K M h n,
    cylinderLogZ_eq_rate hK g M h (by omega : 1 ≤ n), P.cylinderLogZ_eq (by omega : 1 ≤ h)]
  linarith only [he, P.excess_nonneg h, signed_rate_cost hK hg hC hh hn hs P]

/-- For a fixed positive integer aspect, the sign ratio stays bounded
away from zero. This estimate uses only squares up to the long side. -/
theorem seamLoss_le_aspect (hK : 0 ≤ K) (hg : 0 < g) (hC : 0 ≤ C)
    (hh : 3 ≤ h) (hk : 1 ≤ k) (hs : SquareEstimates K g M (h*k) C) :
    seamLoss K g K M h (h*k) ≤ 4*C + C*k := by
  by_cases he : k = 1
  · subst k
    rw [Nat.mul_one] at hs ⊢
    rw [Nat.cast_one, mul_one]
    linarith only [(hs h (by omega) le_rfl).2, hC]
  have hn : h+h ≤ h*k := by
    simpa only [Nat.mul_two] using Nat.mul_le_mul_left h (by omega : 2 ≤ k)
  have h₀ : 1 ≤ h := by omega
  obtain ⟨mono, _, h₁, _⟩ := shiftedRate_properties hK g M h₀
  have hF : 0 ≤ shiftedRate hK g M h k :=
    (mul_nonneg (Nat.cast_nonneg h) (pressureDrop_nonneg hK g M h)).trans
      (h₁.symm.trans_le (mono (show (1 : ℕ) ≤ 1 from le_rfl) hk hk))
  have hp := pressureDrop_upper hK hg h₀
    (hs h (by omega) (by omega)).1 (hs (h+h) (by omega) hn).2
  have hx := sign_cost_le hK hg hC hh hn hs
  rw [Nat.cast_mul] at hx
  unfold shiftedRate at hF
  linarith only [hF, hx, mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private theorem compare_costs (hK : 0 ≤ K) (hg : 0 < g) (hC : 0 ≤ C)
    (hh : 3 ≤ h) (hn : h+h ≤ n) (hs : SquareEstimates K g M n C)
    (hr : n * cylinderRate hK g M h - h * cylinderRate hK g M n ≤
      n * pressureDrop hK g M h - v) :
    seamLoss K g K M h n - coverLoss K g M n h ≤ 5*C - v ∧
    seamLoss K g K M h n - coverLoss K g M (n+n) h ≤ 5*C - v := by
  have hx := sign_cost_le hK hg hC hh hn hs
  have ht := (hs (h+h) (by omega) hn).2
  have hy := pressureDrop_le_coverLoss hK hg hn ht
  have hz := pressureDrop_le_coverLoss hK hg (hn.trans (Nat.le_add_right n n)) ht
  rw [Nat.cast_add] at hz
  have hp := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (pressureDrop_nonneg hK g M h)
  constructor
  · linarith only [hx, hy, hr]
  · linarith only [hx, hz, hr, hp]

/-- For every sufficiently large integer aspect, the transverse cover
costs at both lengths exceed the longitudinal sign cost by a linearly
growing amount, up to a uniform additive constant. -/
theorem exists_cost_bounds (hK : 0 ≤ K) (hg : 0 < g) {a : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hd : TraceDropBound hK g a) (hs : ∀ L, ∀ᶠ M in atTop, SquareEstimates K g M L C) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, 3 ≤ h → ∀ᶠ M : ℕ in atTop,
      let n := h*k
      seamLoss K g K M h n - coverLoss K g M n h ≤ u - v * k ∧
      seamLoss K g K M h n - coverLoss K g M (n+n) h ≤ u - v * k := by
  obtain ⟨c, A, hc, hA, hb⟩ := exists_pressureDrop_bounds hK hg ha hC hd hs
  obtain ⟨m, hmA⟩ := exists_nat_gt (A / (c / 2))
  have hmR : (0 : ℝ) < m := (div_pos hA (by positivity)).trans hmA
  have hm : 1 ≤ m := by exact_mod_cast hmR
  let v := c / 2 / m
  have hv : v * m = c / 2 := div_mul_cancel₀ _ hmR.ne'
  refine ⟨5*C, v, by positivity, div_pos (by positivity) hmR, ?_⟩
  filter_upwards [eventually_ge_atTop (m+m)] with k hk
  intro h hh
  have hhm : h ≤ h*m := Nat.le_mul_of_pos_right _ hm
  have hn : h+h ≤ h*k := by
    simpa only [Nat.mul_two] using Nat.mul_le_mul_left h (by omega : 2 ≤ k)
  filter_upwards [hb h (by omega), hb (h*m) (by omega), hs (h*k)] with M h₁ h₂ hS
  have hcap : h * pressureDrop hK g M (h*m) ≤ c / 2 := by
    have he := h₂.2.trans ((div_lt_iff₀ (by positivity : 0 < c / 2)).mp hmA).le
    rw [Nat.cast_mul] at he
    apply (mul_le_mul_iff_left₀ hmR).mp
    linarith only [he]
  exact compare_costs hK hg hC.le hh hn hS
    (rate_difference hK (by omega) hm hk hv h₁.1 hcap)

end TFIMCKG
