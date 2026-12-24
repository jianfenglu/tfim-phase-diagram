module

public import TFIMCKG.NewResults.Integer.Fourier
public import TFIMCKG.NewResults.Integer.Rectangle
import TFIMCKG.NewResults.Bootstrap.Transverse

/-!
# Signed current identities on a rectangular mesh

Appendix I.6.1, p. 115, L4744–4748 and Appendix J.9.5, pp. 141–142,
L5415–5440. Every observable below is averaged with the normalized
factorial weights on integer counts. In cylinder coordinates the first
axis has length `h` and the second has length `n`. The longitudinal
seam `p` lies in the second direction.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

/-- The two individual winding classes in the opposite-charge estimate. -/
theorem neutralCurrentMean_rectangle_opposite (K g : ℝ) (M h n : ℕ) :
    let s := graphFKSrc (cylinderSrc (w := h) (h := n)) (M := M)
    let d := graphFKDst (cylinderDst (w := h) (h := n)) (M := M)
    let J := graphFKCoupling (V := CylinderVertex h n) M (cylinderCoupling (w := h) (h := n) K K K) g
    let p := transverseSwap h n M
    let q := horizontalSwap h n M
    let x := Real.exp (-seamLoss K g K M h n)
    let y := Real.exp (-seamLoss K g K M n h)
    let z := doubleSignRatio K g M h n
    let W := neutralCurrentMean s d J
    W (fun P => if seamCharge P p = 1 ∧ seamCharge P q = 0 then 1 else 0) = (1-x+y-z)/4 ∧
    W (fun P => if seamCharge P p = 1 ∧ seamCharge P q = 1 then 1 else 0) = (1-x-y+z)/4 := by
  intro s d J p q x y z W
  obtain ⟨hx, hy, hz⟩ := signedRatio_rectangle K g M h n
  unfold W
  constructor <;>
    rw [eq_div_iff (by norm_num : (4 : ℝ) ≠ 0), mul_comm _ 4, neutralCurrentMean_fourier,
      hx, hy, hz] <;>
    simp only [simonChar_add, simonChar_one, simonChar_zero, spin, Bool.false_eq_true,
      ite_false, x, y, z] <;> ring

/-- The five identities of (J.41) together with the corresponding unsigned
longitudinal cover. Both component tests use the entire pooled support.
All three characters carry the same indicator of the consistency event. -/
theorem neutralCurrentPairMean_rectangle (K g : ℝ) (M h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) :
    let s := graphFKSrc (cylinderSrc (w := h) (h := n)) (M := M)
    let d := graphFKDst (cylinderDst (w := h) (h := n)) (M := M)
    let J := graphFKCoupling (V := CylinderVertex h n) M (cylinderCoupling (w := h) (h := n) K K K) g
    let p := transverseSwap h n M
    let q := horizontalSwap h n M
    let A := fun U => ∃ x, fkTwistCompatible s d p U x
    let W := neutralCurrentPairMean s d J
    W (fun _ U => if A U then 1 else 0) = Real.exp (-seamLoss K g K M h n) ∧
    W (fun Q U => if supportNeutral s d Q U q then 1 else 0) = Real.exp (-coverLoss K g M n h) ∧
    W (fun Q U => if A U then simonChar false (seamCharge Q q) else 0) =
      Real.exp (-seamLoss K g K M n h) * doubleSignRatio K g M h n ∧
    W (fun Q U => if A U then simonChar false (liftBit s d p Q U) else 0) =
      Real.exp (-coverLoss K g M h n) * Real.exp (-seamLoss K g K M h (n+n)) ∧
    W (fun Q U => if A U then simonChar false (liftBit s d p Q U + seamCharge Q q) else 0) =
      Real.exp (-coverLoss K g M h n) * doubleSignRatio K g M h (n+n) ∧
    W (fun Q U => if supportNeutral s d Q U p then 1 else 0) = Real.exp (-coverLoss K g M h n) := by
  intro s d J p q A W
  have hZ : fieldLogZ s d J 0 = cylinderLogZ K g K K M h n := rfl
  obtain ⟨hx, hy, hxy⟩ := signedRatio_rectangle K g M h n
  unfold W A
  rw [neutralCurrentPairMean_eq_pooledMean]
  refine ⟨(pooledMean_compatible s d J p).trans hx, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pooledMean_neutral, hZ]
    unfold s d J q
    rw [sheetPartition_horizontalSwap_eq_exp hh, cylinderLogZ_swap K g K K M (h+h) n,
      cylinderLogZ_swap K g K K M h n, ← Real.exp_sub, coverLoss, neg_sub]
  · rw [pooledMean_charge, hxy, hy, mul_comm]
  · rw [pooledMean_half, hZ, seamLoss, neg_sub]
    exact signedLiftWeight_ratio_rectangle K g K M h hn
  · rw [pooledMean_lift, hZ]
    unfold J q
    rw [horizontalSwap_coupling]
    exact signedLiftWeight_ratio_rectangle K g (-K) M h hn
  · rw [pooledMean_neutral, hZ, coverLoss, neg_sub]
    unfold s d J p
    rw [sheetPartition_transverseSwap_eq_exp hn, cylinderLogZ_swap K g K K M (n+n) h, Real.exp_sub]

/-- Exact equality in (J.43), before estimating the exceptional probability.
The exceptional class has odd half-winding and even transverse charge. -/
theorem neutralCurrentPairMean_liftException_eq (K g : ℝ) (M h : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let s := graphFKSrc (cylinderSrc (w := h) (h := n)) (M := M)
    let d := graphFKDst (cylinderDst (w := h) (h := n)) (M := M)
    let J := graphFKCoupling (V := CylinderVertex h n) M (cylinderCoupling (w := h) (h := n) K K K) g
    let p := transverseSwap h n M
    let q := horizontalSwap h n M
    Real.exp (-coverLoss K g M h n) *
        (Real.exp (-seamLoss K g K M h (n+n)) + doubleSignRatio K g M h (n+n)) =
      Real.exp (-seamLoss K g K M h n) + Real.exp (-seamLoss K g K M n h) *
        doubleSignRatio K g M h n -
        4 * neutralCurrentPairMean s d J (fun Q U => if liftException s d p q Q U then 1 else 0) := by
  intro s d J p q
  rw [neutralCurrentPairMean_eq_pooledMean, mul_comm (Real.exp (-seamLoss K g K M n h))]
  exact liftExceptionMass_eq K g M h hn

end TFIMCKG
