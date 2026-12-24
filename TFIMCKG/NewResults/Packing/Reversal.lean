module

public import TFIMCKG.NewResults.Transfer.Torus
public import TFIMCKG.NewResults.Transfer.Excess

/-!
# Odd trace and the spin-reversal seam

Appendix J.1.2, p. 118, L4846–4851. A reversal in the longitudinal
trace is the negative seam after exchanging the spatial axes.
All statements are for a fixed finite mesh.
-/

@[expose] public noncomputable section

namespace TFIMCKG

theorem reverseColumn_involutive (h M : ℕ) : Function.Involutive (reverseColumn h M) := by
  intro x
  funext j t
  rw [reverseColumn_apply, reverseColumn_apply, Bool.not_not]

theorem cylinderTransfer_pow_pos (K g Y : ℝ) {h M n : ℕ} (hn : 1 ≤ n)
    (x y : RodColumn h M) : 0 < (cylinderTransfer K g Y h M ^ n) x y := by
  induction n, hn using Nat.le_induction generalizing x y with
  | base =>
    rw [pow_one]
    exact openKernel_pos _ _ x y
  | succ n _ ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos (fun z _ => mul_pos (ih x z) (openKernel_pos _ _ z y))
      Finset.univ_nonempty

namespace TransferSpectrum

/-- The trace with insertion `(I - P) / 2`, normalized by the Perron root
raised to the same power as the transfer. -/
def oddMass {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}
    (S : TransferSpectrum T) (P : Equiv.Perm X) (n : ℕ) :=
  ((T ^ n).trace - ∑ x, (T ^ n) x (P x)) / (2 * S.root ^ n)

/-- The odd-sector mass is half the normalized trace times the twist deficit. -/
theorem oddMass_eq {K g Y : ℝ} {h M n : ℕ} (S : TransferSpectrum (cylinderTransfer K g Y h M))
    (hn : 1 ≤ n) :
    S.oddMass (reverseColumn h M) n =
      (1 - Real.exp (-seamLoss K g Y M h n)) * (1 + ∑ i, S.ratio i ^ n) / 2 := by
  have htr : 0 < (cylinderTransfer K g Y h M ^ n).trace := by
    rw [S.trace n hn]
    exact mul_pos (pow_pos S.root_pos _) (add_pos_of_pos_of_nonneg zero_lt_one (S.mass_nonneg n))
  have hrev : 0 < ∑ x, (cylinderTransfer K g Y h M ^ n) x (reverseColumn h M x) :=
    Finset.sum_pos (fun x _ => cylinderTransfer_pow_pos K g Y hn x _) Finset.univ_nonempty
  rw [oddMass, seamLoss, neg_sub, cylinderLogZ_swap K g Y (-K), cylinderLogZ_swap K g Y K,
    cylinderLogZ_eq_log_reverse hn, cylinderLogZ_eq_log_trace hn,
    Real.exp_sub, Real.exp_log hrev, Real.exp_log htr]
  have hr := S.root_pos
  field_simp
  rw [S.trace n hn]
  ring

end TransferSpectrum
end TFIMCKG
