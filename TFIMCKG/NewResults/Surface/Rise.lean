module

public import TFIMCKG.NewResults.Surface.Dilation
public import TFIMCKG.NewResults.Surface.Distribution
public import TFIMCKG.NewResults.Surface.Middle

/-!
# The short trace rises before the long cylinder can stay affine

Appendix J.4.3, L5122–5131. Compare lengths W and L directly at each
height. A small error from an affine function at length L forces the
first two moments at length W to be close to one. This contradicts
the odd-sector contribution in the middle. The comparison works with
either the chord slope or the periodic row slope.
-/

@[expose] public noncomputable section
namespace TFIMCKG

/-- Quantitative inputs at the reference circumference W. The trace
bounds have no dependence on a choice of orthonormal eigenbasis. -/
structure FreeTraceRise (K g : ℝ) (M W d m : ℕ) (q η C : ℝ) : Prop where
  small : ∀ j : ℕ, j ≤ 2 → ∀ S : TransferSpectrum (cylinderTransfer K g 0 ((j+1)*d) M),
    (∑ i, S.ratio i ^ W) ≤ q
  rise : ∀ S : TransferSpectrum (cylinderTransfer K g 0 ((m+1)*d) M), η ≤ S.excess W
  band : ∀ j : ℕ, j ≤ 2*m → ∀ S : TransferSpectrum (cylinderTransfer K g 0 ((j+1)*d) M),
    1 + ∑ i, S.ratio i ^ W ≤ C

variable {K g q η C I β : ℝ} {M W L d m : ℕ}

theorem FreeTraceRise.affine_error (F : FreeTraceRise K g M W d m q η C)
    (hK : 0 ≤ K) (hd : 1 ≤ d) (hm : 1 ≤ m) (hW : 1 ≤ W) (hw : W ≤ L)
    (hq : 0 ≤ q) (hη : 4*q ≤ η) (ht : 5*q * ((m:ℝ)^2 * (1+C)) < (η/2)^2)
    (hf : ∀ j : ℕ, j ≤ 2*m → cylinderLogZ K g K 0 M L d + j * β -
      cylinderLogZ K g K 0 M L ((j+1)*d) ∈ Set.Icc 0 I) :
    q < W / (L:ℝ) * (I+C) := by
  by_contra! ha
  let S (j : ℕ) := Classical.choice (exists_cylinderSpectrum hK g 0 ((j+1)*d) M)
  let Z j := cylinderLogZ K g K 0 M W ((j+1)*d) - cylinderLogZ K g K 0 M W d -
    j * (W / (L:ℝ) * β)
  have hpos : 0 ≤ W / (L:ℝ) := by positivity
  have h₀ : scaledCylinderDifference K g M W L d ∈ Set.Icc 0 q := by
    have h := (S 0).scaledCylinderDifference_mem hW hw
    have he : (S 0).excess W ≤ q :=
      (Real.log_le_sub_one_of_pos
        (add_pos_of_pos_of_nonneg zero_lt_one ((S 0).mass_nonneg W))).trans
      (by linarith only [F.small 0 (by omega) (S 0)])
    simpa only [zero_add,one_mul] using
      (show scaledCylinderDifference K g M W L ((0+1)*d) ∈ Set.Icc 0 q from
        ⟨h.1,h.2.trans he⟩)
  have hu (j : ℕ) (hj : j ≤ 2*m) : Real.exp (Z j) ≤ 1 + ∑ i, (S j).ratio i ^ W := by
    refine (Real.exp_le_exp.mpr (show Z j ≤ (S j).excess W from ?_)).trans_eq ?_
    · rw [show Z j = _ from cylinderLogZ_tilted_difference K g M W L d j β]
      exact (sub_le_self _ (mul_nonneg hpos (hf j hj).1)).trans
        ((sub_le_self _ h₀.1).trans ((S j).scaledCylinderDifference_mem hW hw).2)
    · rw [TransferSpectrum.excess,Real.exp_log
        (add_pos_of_pos_of_nonneg zero_lt_one ((S j).mass_nonneg W))]
  have hl (j : ℕ) (hj : j ≤ 2*m) : 1 + (S j).excess W - 2*q ≤ Real.exp (Z j) := by
    have hc : (S j).excess L ≤ C := ((S j).excess_antitone hw).trans
      ((Real.log_le_self (add_nonneg zero_le_one ((S j).mass_nonneg W))).trans
        (F.band j hj (S j)))
    have he := (mul_le_mul_of_nonneg_left (add_le_add (hf j hj).2 hc) hpos).trans ha
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [show Z j = _ from cylinderLogZ_tilted_difference K g M W L d j β,
      (S j).scaledCylinderDifference_eq hW hw]
    linarith only [he,h₀.2]
  obtain ⟨μ,y,hμ,hy,h₁,he⟩ :=
    cylinderLogZ_free_normalized_moments hK g M W hd (W / (L:ℝ) * β)
  apply middle_moment_obstruction hμ hy h₁ hq hη ht
  · simpa only [pow_one] using (show 1-2*q ≤ ∑ i, μ i*y i^1 from
      (show 1-2*q ≤ 1+(S 1).excess W-2*q by linarith only [(S 1).excess_nonneg W]).trans
        ((hl 1 (by omega)).trans_eq (he 1).symm))
  · exact (he 2).trans_le ((hu 2 (by omega)).trans
      (add_le_add_right (F.small 2 le_rfl (S 2)) _))
  · exact (he _).trans_le ((hu _ le_rfl).trans (F.band _ le_rfl _))
  · exact (sub_le_sub (add_le_add_right (F.rise (S m)) 1) le_rfl).trans
      ((hl m (by omega)).trans_eq (he m).symm)

end TFIMCKG
