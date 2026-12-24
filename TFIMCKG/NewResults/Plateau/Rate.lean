module

public import TFIMCKG.NewResults.Transfer.Target

/-!
# Fixed-grid pressure rates

Appendix I.7, L4790–4815. The longitudinal length tends to infinity
on a fixed mesh at a fixed transverse height. All subsequent finite
height comparisons use the same mesh.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open Filter
open scoped Topology

variable {K : ℝ}

/-- A fixed choice of the Perron data for each transverse seam. -/
def cylinderSpectrumOf (hK : 0 ≤ K) (g Y : ℝ) (M h : ℕ) :
    TransferSpectrum (cylinderTransfer K g Y h M) :=
  Classical.choice (exists_cylinderSpectrum hK g Y h M)

/-- Logarithmic growth per unit longitudinal length. -/
def cylinderRate (hK : 0 ≤ K) (g : ℝ) (M h : ℕ) : ℝ :=
  Real.log (cylinderSpectrumOf hK g K M h).root

/-- Loss of longitudinal growth on taking the unsigned transverse double cover. -/
def pressureDrop (hK : 0 ≤ K) (g : ℝ) (M h : ℕ) : ℝ :=
  2 * cylinderRate hK g M h - cylinderRate hK g M (h+h)

/-- The mesh threshold is allowed to depend on the fixed height. -/
def TraceDropBound (hK : 0 ≤ K) (g a : ℝ) : Prop :=
  ∀ h : ℕ, 3 ≤ h → ∀ᶠ M in atTop,
    let S := cylinderSpectrumOf hK g K M h
    a ≤ S.excess h - S.excess (h+h)

variable {g Y : ℝ} {M h n : ℕ}

theorem TransferSpectrum.cylinderLogZ_eq
    (S : TransferSpectrum (cylinderTransfer K g Y h M)) (hn : 1 ≤ n) :
    cylinderLogZ K g K Y M n h = n * Real.log S.root + S.excess n := by
  rw [cylinderLogZ_eq_log_trace hn, S.log_trace hn]

theorem TransferSpectrum.cylinderLogZ_div_tendsto
    (S : TransferSpectrum (cylinderTransfer K g Y h M)) :
    Tendsto (fun n : ℕ => cylinderLogZ K g K Y M n h / n) atTop
      (𝓝 (Real.log S.root)) := by
  have h₀ : Tendsto (fun n : ℕ => S.excess 0 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => S.excess n / n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀
      (fun n => div_nonneg (S.excess_nonneg n) (Nat.cast_nonneg n))
      (fun n => div_le_div_of_nonneg_right (S.excess_antitone (Nat.zero_le n)) (Nat.cast_nonneg n))
  have ht := he.const_add (Real.log S.root)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [S.cylinderLogZ_eq hn,add_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem cylinderLogZ_eq_rate (hK : 0 ≤ K) (g : ℝ) (M h : ℕ) (hn : 1 ≤ n) :
    cylinderLogZ K g K K M n h =
      n * cylinderRate hK g M h + (cylinderSpectrumOf hK g K M h).excess n :=
  (cylinderSpectrumOf hK g K M h).cylinderLogZ_eq hn

theorem cylinderLogZ_div_tendsto_rate (hK : 0 ≤ K) (g : ℝ) (M h : ℕ) :
    Tendsto (fun n : ℕ => cylinderLogZ K g K K M n h / n) atTop
      (𝓝 (cylinderRate hK g M h)) :=
  (cylinderSpectrumOf hK g K M h).cylinderLogZ_div_tendsto

theorem cylinderRate_zero (hK : 0 ≤ K) (g : ℝ) (M : ℕ) :
    cylinderRate hK g M 0 = 0 := by
  refine tendsto_nhds_unique (cylinderLogZ_div_tendsto_rate hK g M 0) ?_
  have hz (n : ℕ) : cylinderLogZ K g K K M n 0 = 0 := by
    simp [cylinderLogZ,fieldLogZ,disorderedIsingWeight,fkSpinWeight]
  simp only [hz,zero_div]
  exact tendsto_const_nhds

end TFIMCKG
