module

public import TFIMCKG.NewResults.Lift.Character
public import TFIMCKG.NewResults.Lift.Torus
public import TFIMCKG.NewResults.Lift.Reduction

/-!
# Signed lifts in cylinder coordinates

Appendix J.9.5, L5413–5454. The long direction is the second axis.
The periodic direction of length h is the first axis. Use exactly
the same support measure and labeling for both signs.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical

/-- Mass of (A,U=1,V=0) at a fixed mesh with n in the long direction. -/
def liftExceptionMass (K g : ℝ) (M h n : ℕ) :=
  pooledMean (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (graphFKCoupling M (cylinderCoupling K K K) g) (fun Q U =>
      if liftException (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (transverseSwap h n M) (horizontalSwap h n M) Q U then 1 else 0)

private theorem lift_partition (K g X : ℝ) (M h : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ x, ∑ y, signedLiftWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K X K) g) (transverseSwap h n M) x y) =
    Real.exp (cylinderLogZ K g X (-K) M h (n+n)) := by
  rw [cylinderLogZ_eq_log_sum_signedLiftWeight_seam _ _ _ _ _ hn, Real.exp_log]
  exact Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ => Real.exp_pos _)
    Finset.univ_nonempty) Finset.univ_nonempty

private theorem lift_both_coupling (K g : ℝ) (h n M : ℕ) :
    sheetSign (exteriorSpinXor (transverseSwap h n M) (horizontalSwap h n M)) *
      graphFKCoupling M (cylinderCoupling K K K) g =
      graphFKCoupling M (cylinderCoupling K (-K) (-K)) g := by
  rw [← horizontalSwap_coupling, ← transverseSwap_coupling, ← mul_assoc]
  congr 1
  funext e
  simp only [sheetSign,Pi.mul_apply,exteriorSpinXor]
  split_ifs <;> grind

/-- The exact equality in (J.43), with no asymptotic errors. -/
theorem liftExceptionMass_eq (K g : ℝ) (M h : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-coverLoss K g M h n) *
        (Real.exp (-seamLoss K g K M h (n+n)) + doubleSignRatio K g M h (n+n)) =
      Real.exp (-seamLoss K g K M h n) + doubleSignRatio K g M h n *
        Real.exp (-seamLoss K g K M n h) - 4 * liftExceptionMass K g M h n := by
  have he := lifted_character_sum (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (transverseSwap h n M) (horizontalSwap h n M) (graphFKCoupling M (cylinderCoupling K K K) g)
  dsimp only [signedRatio] at he
  rw [horizontalSwap_coupling,lift_partition _ _ _ _ _ hn,lift_partition _ _ _ _ _ hn,
    lift_both_coupling,transverseSwap_coupling] at he
  have cancel (a b c : ℝ) : a - b + (c - a) = c - b := by ring
  rw [mul_add,coverLoss,seamLoss,seamLoss,seamLoss,doubleSignRatio,doubleSignRatio,
    ← Real.exp_add, ← Real.exp_add, neg_sub,neg_sub,neg_sub,neg_sub,
    cancel,cancel, Real.exp_sub,Real.exp_sub,
    cylinderLogZ_swap K g K (-K) M n h,cylinderLogZ_swap K g K K M n h]
  exact he

/-- The probabilistic inequality (J.46) with the mesh limit inside the
height limit and the aspect held fixed. -/
def LiftSelectionBound (K g : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
    liftExceptionMass K g M h (h*k) ≤ Real.exp (-coverLoss K g M (h*k) h) + ε

theorem LiftSelectionBound.additive {K g : ℝ} (hl : LiftSelectionBound K g) :
    AdditiveLiftBound K g := by
  filter_upwards [eventually_ge_atTop 1] with k hk
  intro ε hε
  filter_upwards [hl k hk (ε/4) (by positivity),eventually_ge_atTop 1] with h hh h₁
  filter_upwards [hh] with M hm
  dsimp only
  rw [liftExceptionMass_eq _ _ _ _ (Nat.mul_pos h₁ hk)]
  have hp := mul_nonneg (show 0 ≤ doubleSignRatio K g M h (h*k) from (Real.exp_pos _).le)
    (Real.exp_pos (-seamLoss K g K M (h*k) h)).le
  linarith only [hm,hp]

theorem rod_polynomial_gap_of_selection_of_inputs
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g)
    (hl : LiftSelectionBound (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg :=
  rod_polynomial_gap_of_additive_of_inputs hBG hDSS g hg hl.additive

end TFIMCKG
