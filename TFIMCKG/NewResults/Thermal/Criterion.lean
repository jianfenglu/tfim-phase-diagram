module

public import TFIMCKG.NewResults.Thermal.Winding

/-!
# The physical doubling criterion including its closed endpoint

Appendix I.5.2–3, L4698–4712. First take the limit in a bound with
no smallness hypothesis. This also handles the boundary value 1/6,
where the mesh deficits need not approach from below.
-/

public section
namespace TFIMCKG
open Filter
open scoped Topology

variable {K g : ℝ} {n : ℕ}

theorem thermalWinding_rotated (hK : 0 ≤ K) (hg : 0 < g) (hn : 1 ≤ n) :
    thermalWinding K g (n+n) ≤
      2 * (Real.exp (thermalSeamLoss K g K (n+n) n) - 1)^2 := by
  have h := (((seamLoss_tendsto K g K hg (n+n) n).rexp.sub_const 1).pow 2).const_mul 2
  refine le_of_tendsto_of_tendsto' (squareWinding_tendsto K g hg (n+n)) h fun M => ?_
  obtain ⟨S⟩ := exists_cylinderSpectrum hK g K (n+n) M
  have hp := Real.exp_le_exp.mpr (S.excess_le_seamLoss hK hg hn)
  rw [TransferSpectrum.excess,Real.exp_log
    (add_pos_of_pos_of_nonneg zero_lt_one (S.mass_nonneg n)),add_comm,← le_sub_iff_add_le] at hp
  have hm := S.square_tail.trans (pow_le_pow_left₀ (S.mass_nonneg n) hp 2)
  have hu : 1 ≤ n+n := by omega
  exact (S.twist_le_odd hu).trans (mul_le_mul_of_nonneg_left
    ((S.oddMass_le hu).trans hm) zero_le_two)

theorem thermalWinding_double (hK : 0 ≤ K) (hg : 0 < g) (hn : 1 ≤ n)
    (hd : thermalWinding K g n ≤ 1/6) :
    thermalWinding K g (n+n) ≤ 32 * thermalWinding K g n ^ 2 := by
  let d := thermalWinding K g n
  let t := thermalSeamLoss K g K (n+n) n
  have hd' : 0 ≤ d := thermalWinding_nonneg hK hg.le n
  have hD : 0 < 1-d := by unfold d; linarith only [hd]
  have hu : 1 - Real.exp (-t) ≤ 2*d/(1-d) := by
    obtain ⟨h₁,h₂⟩ := thermalSeamLoss_transverse_chain K g hn hK hg.le
    simpa only [d,thermalWinding,sub_sub_cancel] using h₁.trans h₂
  have h₁ : 1-3*d ≤ Real.exp (-t)*(1-d) := by
    linarith only [(le_div_iff₀ hD).mp hu]
  have h₂ : 1-d ≤ Real.exp (-t)*(1+4*d)*(1-d) := by
    have hb : d ≤ 1/6 := hd
    linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 1+4*d),
      mul_le_mul_of_nonneg_left hb hd']
  have he : Real.exp t - 1 ≤ 4*d := by
    conv_lhs at h₂ => rw [← one_mul (1-d)]
    have hb := (mul_le_mul_iff_left₀ hD).mp h₂
    rw [Real.exp_neg, inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _)] at hb
    linarith only [hb]
  have h₀ := Real.one_le_exp_iff.mpr (show 0 ≤ t from thermalSeamLoss_nonneg hK hg.le hK _ _)
  have hf := pow_le_pow_left₀ (sub_nonneg.mpr h₀) he 2
  exact (thermalWinding_rotated hK hg hn).trans (show 2 * (Real.exp t - 1)^2 ≤ 32*d^2 by
    linarith only [hf])

theorem thermalWinding_dyadic (hK : 0 ≤ K) (hg : 0 < g) (hn : 1 ≤ n)
    (hd : 32 * thermalWinding K g n < 1) (j : ℕ) :
    32 * thermalWinding K g (2^j*n) ≤ (32 * thermalWinding K g n)^(2^j) := by
  have hu := (squareWinding_tendsto K g hg n).const_mul 32
  rw [Nat.mul_comm _ n]
  refine le_of_tendsto_of_tendsto ((squareWinding_tendsto K g hg _).const_mul 32)
    (hu.pow _) ?_
  filter_upwards [hu.eventually_lt_const hd] with M hM
  exact squareWinding_dyadic hK hg M hn hM.le j

end TFIMCKG
