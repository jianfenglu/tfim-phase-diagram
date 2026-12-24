module

public import TFIMCKG.NewResults.Surface.Step
public import TFIMCKG.NewResults.Transfer.Excess

/-!
# Comparing two periodic lengths at one free height

Appendix J.4.3 and J.8.2, L5116–5119 and L5300–5303. We can keep
both lengths finite. Subtracting the log partition at the longer
length with coefficient W/L cancels the leading eigenvalue exactly.
The remaining log cost is between zero and the shorter trace excess.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {K g : ℝ} {d W L M h m : ℕ}

def scaledCylinderDifference (K g : ℝ) (M W L h : ℕ) :=
  cylinderLogZ K g K 0 M W h - W / (L:ℝ) * cylinderLogZ K g K 0 M L h

theorem TransferSpectrum.scaledCylinderDifference_eq
    (S : TransferSpectrum (cylinderTransfer K g 0 h M)) (hW : 1 ≤ W) (hw : W ≤ L) :
    scaledCylinderDifference K g M W L h = S.excess W - W / (L:ℝ) * S.excess L := by
  rw [scaledCylinderDifference,cylinderLogZ_eq_log_trace hW,
    cylinderLogZ_eq_log_trace (hW.trans hw),S.log_trace hW,S.log_trace (hW.trans hw)]
  have hL := hW.trans hw
  field_simp
  ring

theorem TransferSpectrum.scaledCylinderDifference_mem
    (S : TransferSpectrum (cylinderTransfer K g 0 h M)) (hW : 1 ≤ W) (hw : W ≤ L) :
    scaledCylinderDifference K g M W L h ∈ Set.Icc 0 (S.excess W) := by
  rw [S.scaledCylinderDifference_eq hW hw]
  have hf : W / (L:ℝ) ≤ 1 :=
    (div_le_one (by have := hW.trans hw; positivity)).mpr (Nat.cast_le.mpr hw)
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left (S.excess_nonneg L) hf).trans
    (S.excess_antitone hw)),sub_le_self _ (mul_nonneg (by positivity) (S.excess_nonneg _))⟩

/-- The other orientation of (J.21), keeping the comparison length finite. -/
theorem cylinderLogZ_tilted_difference (K g : ℝ) (M W L d j : ℕ) (β : ℝ) :
    cylinderLogZ K g K 0 M W ((j+1)*d) - cylinderLogZ K g K 0 M W d -
      j * (W / (L:ℝ) * β) =
    scaledCylinderDifference K g M W L ((j+1)*d) - scaledCylinderDifference K g M W L d -
      W / (L:ℝ) * (cylinderLogZ K g K 0 M L d + j*β - cylinderLogZ K g K 0 M L ((j+1)*d)) := by
  unfold scaledCylinderDifference
  ring

/-- Log interaction of two deleted bond seams separated by d on an L by L torus. -/
def seamDeletionInteraction (K g : ℝ) (M L d : ℕ) :=
  cylinderLogZ K g K K M L L + cylinderLogZ K g K 0 M L d +
    cylinderLogZ K g K 0 M L (L-d) - 2 * cylinderLogZ K g K 0 M L L

/-- The slope from the periodic row bounds every earlier height deficit
by the log interaction. Each term uses the same finite circumference. -/
theorem seamDeletionInteraction_dominates
    (S : TransferSpectrum (cylinderTransfer K g K L M)) (hd : 1 ≤ d)
    (hdh : d ≤ h) (hh : h ≤ L) (hdL : d < L) :
    cylinderLogZ K g K 0 M L d + ((h:ℝ)-d) * Real.log S.root -
      cylinderLogZ K g K 0 M L h ∈ Set.Icc 0 (seamDeletionInteraction K g M L d) := by
  refine ⟨sub_nonneg.mpr (cylinderLogZ_free_step S hd hdh),?_⟩
  have ha := cylinderLogZ_free_step S (hd.trans hdh) hh
  have hb := cylinderLogZ_free_step S (by omega : 1 ≤ L-d) (Nat.sub_le L d)
  rw [Nat.cast_sub hdL.le] at hb
  have hL : 1 ≤ L := by omega
  rw [seamDeletionInteraction,cylinderLogZ_eq_log_trace hL K g K M L,S.log_trace hL]
  linarith only [ha,hb,S.excess_nonneg L]

end TFIMCKG
