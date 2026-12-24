module

public import TFIMCKG.NewResults.Winding.Decay
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Finite doubling from the relative lift

J.9.5–6, L5451–5463. Use a fixed finite list of dyadic aspects.
The square estimates at finitely many sizes control the first
signed ratio. A relative bound at each aspect in the list forces a
good cover on the same mesh. No limiting transfer space is required.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter

variable {K g C : ℝ} {h L M n k : ℕ}

private theorem logZ_mult (hK : 0 ≤ K) (g Y : ℝ) (M w : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k) :
    cylinderLogZ K g K Y M (h*k) w ≤ k * cylinderLogZ K g K Y M h w := by
  have he := cylinderLogZ_le_of_le hK g Y M w hh (Nat.le_mul_of_pos_right h hk)
  rw [Nat.cast_mul,mul_assoc] at he
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (h:ℝ))).mp he

private theorem SquareEstimates.dyadic (hC : 0 ≤ C) (hs : SquareEstimates K g M L C)
    (hh : 3 ≤ h) (j : ℕ) (hl : h * 2^j ≤ L) :
    ((2:ℝ)^j)^2 * cylinderLogZ K g K K M h h -
       cylinderLogZ K g K K M (h * 2^j) (h * 2^j) ≤ (((2:ℝ)^j)^2 - 1) * C := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hone : h ≤ h * 2^j := Nat.le_mul_of_pos_right _ (by positivity)
    rw [pow_succ, mul_two, Nat.mul_add] at hl
    have hle : h * 2^j ≤ L := by omega
    have hd := (hs _ (hh.trans hone) hle).1
    unfold squareDefect at hd
    rw [pow_succ (2:ℝ) j, pow_succ (2:ℕ) j, mul_two (2^j:ℕ), Nat.mul_add]
    linarith only [hd, ih hle, hC]

/-- Lower bound exp(-k C) for the length-kh longitudinal twist, for
k a power of two. -/
theorem SquareEstimates.seamLoss_dyadic (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hs : SquareEstimates K g M L C) (hh : 3 ≤ h) (j : ℕ) (hl : h * 2^j ≤ L) :
    seamLoss K g K M h (h*2^j) ≤ (2:ℝ)^j * C := by
  have hk : 1 ≤ (2:ℕ)^j := by exact Nat.one_le_pow _ _ (by decide)
  have hn : h ≤ h*2^j := Nat.le_mul_of_pos_right _ hk
  have he := (hs _ (hh.trans hn) hl).2
  have hu := logZ_mult hK g K M h (by omega : 1 ≤ h) hk
  have ht := logZ_mult hK g (-K) M (h*2^j) (by omega : 1 ≤ h) hk
  rw [cylinderLogZ_swap K g K K M (h*2^j) h] at hu
  push_cast at hu ht
  unfold seamLoss at he ⊢
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^j)).mp
  linarith only [he,ht,hs.dyadic hC hh j hl,
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2:ℝ)^j)]

/-- Negative log of the left side in (J.45). Width h and height n in the
forward graph correspond to lengths n and h after exchanging axes. -/
def relativeLoss (K g : ℝ) (M h n : ℕ) :=
  coverLoss K g M h n + seamLoss K g K M h (n+n) - seamLoss K g K M h n

/-- A fixed threshold weaker than the asymptotic lower bound of (J.45).
The height threshold can depend on each fixed k. -/
def RelativeCoverBound (K g : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ᶠ h : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
    relativeLoss K g M h (h*k) ≤ Real.log (4/3)

private theorem coverList_loss (hK : 0 ≤ K) (hg : 0 < g) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (N : ℕ)
    (hr : ∀ i, i < N → relativeLoss K g M h (h*(k*2^i)) ≤ Real.log (4/3))
    (hs : seamLoss K g K M h (h*k) < (N:ℝ) * (Real.log (3/2) - Real.log (4/3))) :
    GoodCover K g M h (k*2^N) := by
  by_contra hb
  have hd (i : ℕ) (hi : i < N) :
      seamLoss K g K M h (h*(k*2^(i+1))) + (Real.log (3/2) - Real.log (4/3)) ≤
      seamLoss K g K M h (h*(k*2^i)) := by
    have hl : h * (k * 2^i) ≤ h * (k * 2^N) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi.le))
    have hc : Real.log (3/2) < coverLoss K g M h (h*(k*2^i)) :=
      lt_of_not_ge fun hle => hb ⟨h * (k * 2^i), Nat.mul_pos hh (Nat.mul_pos hk (by positivity)), hl, hle⟩
    have he := hr i hi
    unfold relativeLoss at he
    rw [pow_succ,← mul_assoc k,← mul_assoc h _ 2,mul_two]
    linarith only [he,hc]
  have hx (i : ℕ) (hi : i ≤ N) : seamLoss K g K M h (h*(k*2^i)) +
      (i:ℝ) * (Real.log (3/2) - Real.log (4/3)) ≤ seamLoss K g K M h (h*k) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [hd i hi, ih (by omega)]
  linarith only [hx N le_rfl, hs,seamLoss_nonneg hK hg hK M h (h*(k*2^N))]

theorem RelativeCoverBound.goodCover (hK : 0 ≤ K) (hg : 0 < g) (hC : 0 ≤ C)
    (hs : ∀ L, ∀ᶠ M in atTop, SquareEstimates K g M L C)
    (hr : RelativeCoverBound K g) :
    ∃ B, 1 ≤ B ∧ ∀ᶠ h in atTop, ∀ᶠ M in atTop, GoodCover K g M h B := by
  obtain ⟨k₀,hk⟩ := eventually_atTop.mp hr
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt k₀ (by decide : 1 < (2:ℕ))
  let k := 2^j
  have hk' : 1 ≤ k := Nat.one_le_pow _ _ (by decide)
  let e := Real.log (3/2) - Real.log (4/3)
  have he : 0 < e :=
    sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num : (4:ℝ)/3 < 3/2))
  obtain ⟨N,hN⟩ := exists_nat_gt ((k:ℝ)*C / e)
  refine ⟨k*2^N, Nat.mul_pos hk' (by positivity), ?_⟩
  have hl : ∀ᶠ h in atTop, ∀ i ∈ Finset.range N, ∀ᶠ M in atTop,
      relativeLoss K g M h (h*(k*2^i)) ≤ Real.log (4/3) := by
    refine (eventually_all_finset _).mpr fun i _ => hk _ ?_
    exact hj.le.trans (Nat.le_mul_of_pos_right k (by positivity))
  filter_upwards [hl,eventually_ge_atTop 3] with h hh h₃
  filter_upwards [(eventually_all_finset _).mpr hh,hs (h*k)] with M hm hsq
  apply coverList_loss hK hg (by omega) hk' N (fun i hi => hm i (Finset.mem_range.mpr hi))
  have ht := hsq.seamLoss_dyadic hK hC h₃ j le_rfl
  exact ht.trans_lt (by simpa [k] using (div_lt_iff₀ he).mp hN)

theorem rod_polynomial_gap_of_pressure_and_relative_of_inputs
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g)
    (hd : ∃ C, 0 ≤ C ∧ SquarePressureBound (tfimThermalCriticalCoupling g) g C)
    (hr : RelativeCoverBound (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg := by
  have hK := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨C,hC,hd⟩ := hd
  have hs := hd.critical hBG hC hg
  obtain ⟨B,hB,hb⟩ := hr.goodCover hK hg (by positivity : 0 ≤ C+2) hs
  obtain ⟨H,hH⟩ := eventually_atTop.mp hb
  apply rod_polynomial_gap_of_square_and_cover_of_inputs hDSS hK hg
  refine ⟨C+2,B,H,by positivity,hB,fun L => ?_⟩
  have hx : ∀ᶠ M in atTop, ∀ h ∈ Finset.Icc H L,
      GoodCover (tfimThermalCriticalCoupling g) g M h B :=
    (eventually_all_finset _).mpr fun h hh => hH h (Finset.mem_Icc.mp hh).1
  refine (tendsto_rodGridIndex.eventually ((hs L).and hx)).frequently.mono ?_
  exact fun _ hu => ⟨hu.1,fun h hl hh => hu.2 h (Finset.mem_Icc.mpr ⟨hl,hh⟩)⟩

end TFIMCKG
