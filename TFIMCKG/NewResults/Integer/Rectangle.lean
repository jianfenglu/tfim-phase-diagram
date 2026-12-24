module

public import TFIMCKG.NewResults.Lift.Ratio
import TFIMCKG.NewResults.Bootstrap.Transverse

/-!
# Rectangular seams and both coordinate covers

Appendix J.9.5, pp. 141–142, L5415–5432. The long direction of length
`n` is the second spatial axis. Swapping the axes transports every spin
and every edge of the cover and leaves the time coordinate unchanged.
-/

public noncomputable section
namespace TFIMCKG

/-- Swapping sheets at the short seam doubles the first period. The other
seam may have an arbitrary coupling, which is transported on both sheets. -/
theorem sheetPartition_horizontalSwap_eq_exp {h : ℕ} (hh : 1 ≤ h)
    (K g Y : ℝ) (M n : ℕ) :
    sheetPartition (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K Y) g) (horizontalSwap h n M) 0 0 =
      Real.exp (cylinderLogZ K g K Y M (h+h) n) := by
  rw [← sheetPartition_transverseSwap_eq_exp hh]
  let v := Equiv.prodComm (Fin h) (Fin n)
  let t := Equiv.refl (Fin (M+1))
  let ev := Equiv.prodCongr v t
  let ee := Equiv.sumCongr (Equiv.prodCongr ((Equiv.sumCongr v v).trans (Equiv.sumComm _ _)) t) ev
  let F := Equiv.arrowCongr ev (Equiv.refl Bool)
  unfold sheetPartition
  refine Fintype.sum_equiv F _ _ fun x => Fintype.sum_equiv F _ _ fun y => ?_
  simp only [sheetPairWeight, Pi.zero_apply, add_zero, sub_zero, zero_mul, Finset.sum_const_zero]
  refine congrArg Real.exp (Fintype.sum_equiv ee _ _ fun e => ?_)
  rcases e with ⟨⟨i,j⟩ | ⟨i,j⟩,u⟩ | ⟨⟨i,j⟩,u⟩ <;> rfl

/-- The three nontrivial seam labels on the same base mesh. -/
theorem signedRatio_rectangle (K g : ℝ) (M h n : ℕ) :
    let s := graphFKSrc (cylinderSrc (w := h) (h := n)) (M := M)
    let d := graphFKDst (cylinderDst (w := h) (h := n)) (M := M)
    let J := graphFKCoupling (V := CylinderVertex h n) M (cylinderCoupling (w := h) (h := n) K K K) g
    let p := transverseSwap h n M
    let q := horizontalSwap h n M
    signedRatio s d J p = Real.exp (-seamLoss K g K M h n) ∧
    signedRatio s d J q = Real.exp (-seamLoss K g K M n h) ∧
    signedRatio s d J (exteriorSpinXor p q) = doubleSignRatio K g M h n := by
  intro s d J p q
  have hx : sheetSign (exteriorSpinXor p q) = sheetSign p * sheetSign q := by
    funext e
    have hs (a b : Bool) :
        (if a ^^ b then (-1 : ℝ) else 1) = (if a then -1 else 1) * (if b then -1 else 1) := by
      cases a <;> cases b <;> norm_num
    exact hs (p e) (q e)
  simp only [signedRatio, hx, mul_assoc, p, q, J, horizontalSwap_coupling, transverseSwap_coupling,
    seamLoss, neg_sub]
  rw [cylinderLogZ_swap K g K (-K) M n h, cylinderLogZ_swap K g K K M n h]
  exact ⟨rfl, rfl, rfl⟩

/-- One sign on the longitudinal double cover. The parameter `X` is
the short seam coupling pulled back to both halves of the long direction. -/
theorem signedLiftWeight_ratio_rectangle (K g X : ℝ) (M h : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ x, ∑ y, signedLiftWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K X K) g) (transverseSwap h n M) x y) /
        Real.exp (2 * cylinderLogZ K g K K M h n) =
    Real.exp (-coverLoss K g M h n) *
      Real.exp (cylinderLogZ K g X (-K) M h (n+n) - cylinderLogZ K g K K M h (n+n)) := by
  have cancel (a b c : ℝ) : -(a - b) + (c - b) = c - a := by ring
  rw [← Real.exp_add, coverLoss, cancel, Real.exp_sub,
    cylinderLogZ_eq_log_sum_signedLiftWeight_seam K g X M h hn, Real.exp_log]
  exact Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ => Real.exp_pos _)
    Finset.univ_nonempty) Finset.univ_nonempty

end TFIMCKG
