module

public import TFIMCKG.NewResults.Bootstrap.Transverse
public import TFIMCKG.NewResults.Packing.Tail

/-!
# Small winding squares under doubling

Appendix I.5.2, pp. 113–114. All the ratios are evaluated on the
same time mesh. Rotation puts the short transfer power on the
doubled transverse height. Only then can we square the tail.
-/

@[expose] public noncomputable section
namespace TFIMCKG

def squareWinding (K g : ℝ) (M n : ℕ) := 1 - Real.exp (-seamLoss K g K M n n)

variable {K g : ℝ} {M n : ℕ}

theorem squareWinding_nonneg (hK : 0 ≤ K) (hg : 0 < g) (M n : ℕ) :
    0 ≤ squareWinding K g M n :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (seamLoss_nonneg hK hg hK M n n)))

private theorem rotated_ratio {D Z : ℝ} (hZ : 0 < Z) (hd : 0 ≤ 1-D)
    (hp : D * (1-Z) ≤ 1-D^2) (h : 1-D ≤ 1/6) :
    Z⁻¹ - 1 ≤ 2*(1-D)/(1-3*(1-D)) ∧
      2*(1-D)/(1-3*(1-D)) ≤ 4*(1-D) := by
  have h₁ : 0 < 1-3*(1-D) := by linarith
  have h₂ : 1-3*(1-D) ≤ D*Z := by linarith only [hp,sq_nonneg (1-D)]
  constructor
  · rw [le_div_iff₀ h₁,sub_mul,one_mul,sub_le_iff_le_add,inv_mul_le_iff₀ hZ]
    linarith only [h₂]
  · rw [div_le_iff₀ h₁]
    linarith only [mul_le_mul_of_nonneg_left h hd]

theorem TransferSpectrum.mass_rotated_chain
    (S : TransferSpectrum (cylinderTransfer K g K (n+n) M))
    (hK : 0 ≤ K) (hg : 0 < g) (hn : 1 ≤ n) (hd : squareWinding K g M n ≤ 1/6) :
    let d := squareWinding K g M n
    let Z := Real.exp (-seamLoss K g K M (n+n) n)
    (∑ i, S.ratio i ^ n) ≤ Z⁻¹ - 1 ∧ Z⁻¹ - 1 ≤ 2*d/(1-3*d) ∧ 2*d/(1-3*d) ≤ 4*d := by
  refine ⟨?_,rotated_ratio (Real.exp_pos _) (squareWinding_nonneg hK hg M n)
    (seamLoss_transverse K g M hn hK hg) hd⟩
  have hp := Real.exp_le_exp.mpr (S.excess_le_seamLoss hK hg hn)
  rw [excess, Real.exp_log (add_pos_of_pos_of_nonneg zero_lt_one (S.mass_nonneg n))] at hp
  rw [Real.exp_neg,inv_inv,le_sub_iff_add_le,add_comm]
  exact hp

theorem TransferSpectrum.mass_rotated (S : TransferSpectrum (cylinderTransfer K g K (n+n) M))
    (hK : 0 ≤ K) (hg : 0 < g) (hn : 1 ≤ n) (hd : squareWinding K g M n ≤ 1/6) :
    (∑ i, S.ratio i ^ n) ≤ 4 * squareWinding K g M n := by
  obtain ⟨h₁,h₂,h₃⟩ := S.mass_rotated_chain hK hg hn hd
  exact h₁.trans (h₂.trans h₃)

theorem TransferSpectrum.square_tail (S : TransferSpectrum (cylinderTransfer K g K (n+n) M)) :
    (∑ i, S.ratio i ^ (n+n)) ≤ (∑ i, S.ratio i ^ n)^2 :=
  S.mass_power_le le_rfl (by norm_num) (by omega)

/-- (I.12) needs no sharpness input. -/
theorem squareWinding_double (hK : 0 ≤ K) (hg : 0 < g) (M : ℕ)
    (hn : 1 ≤ n) (hd : squareWinding K g M n ≤ 1/6) :
    squareWinding K g M (n+n) ≤ 32 * squareWinding K g M n ^ 2 := by
  obtain ⟨S⟩ := exists_cylinderSpectrum hK g K (n+n) M
  have hs := S.square_tail.trans
    (pow_le_pow_left₀ (S.mass_nonneg n) (S.mass_rotated hK hg hn hd) 2)
  have hn' : 1 ≤ n+n := by omega
  exact (S.twist_le_odd hn').trans ((mul_le_mul_of_nonneg_left ((S.oddMass_le hn').trans hs)
    (by norm_num : (0:ℝ) ≤ 2)).trans (by ring_nf; exact le_rfl))

theorem squareWinding_dyadic (hK : 0 ≤ K) (hg : 0 < g) (M : ℕ)
    (hn : 1 ≤ n) (hd : 32 * squareWinding K g M n ≤ 1) (j : ℕ) :
    32 * squareWinding K g M (n*2^j) ≤ (32 * squareWinding K g M n)^(2^j) := by
  have hd' := squareWinding_nonneg hK hg M n
  induction j with
  | zero => simp
  | succ j ih =>
    have hu := ih.trans (pow_le_one₀ (by positivity) hd)
    have hf := squareWinding_double hK hg M (Nat.mul_pos hn (by positivity) : 1 ≤ n*2^j) (by linarith only [hu])
    have hp := pow_le_pow_left₀
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) (squareWinding_nonneg hK hg M _)) ih 2
    rw [pow_succ,← Nat.mul_assoc, Nat.mul_two,pow_mul]
    linarith only [hp,hf]

end TFIMCKG
