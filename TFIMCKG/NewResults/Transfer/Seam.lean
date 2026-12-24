module

public import TFIMCKG.NewResults.Transfer.Cycle
public import TFIMCKG.NewResults.Mask.Twist
import TFIMCKG.NewResults.Mask.Signed

/-!
# Signed transverse seams

We keep the full edge list and put a zero coupling on the absent seam
of an open strip. These are counting-measure log partitions.
-/

@[expose] public noncomputable section
namespace TFIMCKG

def cylinderLogZ (K g X Y : ℝ) (M w h : ℕ) :=
  fieldLogZ (graphFKSrc (cylinderSrc (w := w) (h := h))) (graphFKDst cylinderDst)
    (graphFKCoupling M (cylinderCoupling K X Y) g) 0

/-- Loss in log partition on reversing the y seam, with x seam X. -/
def seamLoss (K g X : ℝ) (M w h : ℕ) :=
  cylinderLogZ K g X K M w h - cylinderLogZ K g X (-K) M w h

variable {K g X : ℝ} {w h M : ℕ}

theorem transverseSwap_coupling (K g X : ℝ) (w h M : ℕ) :
    sheetSign (transverseSwap w h M) * graphFKCoupling M (cylinderCoupling K X K) g =
      graphFKCoupling M (cylinderCoupling K X (-K)) g := by
  funext e
  rcases e with ⟨⟨i,j⟩|⟨i,j⟩,t⟩ | ⟨⟨i,j⟩,t⟩
  · simp [sheetSign, transverseSwap]
    rfl
  · by_cases hj : j.val + 1 = h <;>
      simp [sheetSign, transverseSwap, cylinderCoupling, graphFKCoupling, axialCoupling, hj, neg_div]
  · simp [sheetSign, transverseSwap]
    rfl

theorem seamLoss_nonneg (hK : 0 ≤ K) (hg : 0 < g) (hX : 0 ≤ X) (M w h : ℕ) :
    0 ≤ seamLoss K g X M w h := by
  have hJ : 0 ≤ graphFKCoupling (V := CylinderVertex w h) M
      (cylinderCoupling (w := w) (h := h) K X K) g :=
    graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hX hK)
  have h₁ := fieldLogZ_signed_le (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) hJ
    (fun e => (abs_sheetSign (transverseSwap w h M) e).le)
  rw [transverseSwap_coupling] at h₁
  exact sub_nonneg.mpr h₁

theorem seamLoss_free_le (hK : 0 ≤ K) (hg : 0 < g) (M w h : ℕ) :
    seamLoss K g 0 M w h ≤ seamLoss K g K M w h := by
  have hJ : 0 ≤ graphFKCoupling (V := CylinderVertex w h) M
      (cylinderCoupling (w := w) (h := h) K 0 K) g :=
    graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK le_rfl hK)
  have hl : graphFKCoupling (V := CylinderVertex w h) M
      (cylinderCoupling (w := w) (h := h) K 0 K) g ≤
      graphFKCoupling M (cylinderCoupling K K K) g := by
    intro e
    rcases e with ⟨⟨i,j⟩|⟨i,j⟩,t⟩ | ⟨⟨i,j⟩,t⟩
    · simp only [graphFKCoupling,cylinderCoupling,axialCoupling,ite_self]
      split <;> simp
      positivity
    · exact le_rfl
    · exact le_rfl
  have h₁ := fieldLogZ_signed_ratio_antitone (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    hJ hl (fun e => (abs_sheetSign (transverseSwap w h M) e).le)
  rw [transverseSwap_coupling, transverseSwap_coupling] at h₁
  rw [← neg_le_neg_iff, seamLoss, seamLoss, neg_sub, neg_sub]
  exact h₁

theorem row_cover_le_seamLoss (hK : 0 ≤ K) (hg : 0 < g) (hh : 1 ≤ h)
    (M w : ℕ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    let T := openKernel (rowEnergy (w := w) (M := M) K g a r) (columnPair K)
    2 * Real.log ((T ^ h).trace) - Real.log ((T ^ (h+h)).trace) ≤ seamLoss K g 0 M w h := by
  have hJ : 0 ≤ graphFKCoupling (V := CylinderVertex w h) M
      (cylinderCoupling (w := w) (h := h) K 0 K) g :=
    graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK le_rfl hK)
  have h₁ := twist_le_sheetPartition (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    hJ (transverseSwap w h M) (add_nonneg (smul_nonneg ha (stripField_nonneg hK false))
      (smul_nonneg hr (stripField_nonneg hK true)))
  rw [transverseSwap_coupling, sheetPartition_eq_trace_rowEnergy hh,
    fieldLogZ_eq_log_trace_rowEnergy hh] at h₁
  intro T
  rw [← neg_le_neg_iff, seamLoss, neg_sub, neg_sub]
  exact h₁

end TFIMCKG
