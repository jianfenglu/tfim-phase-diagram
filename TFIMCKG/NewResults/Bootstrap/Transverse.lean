module

public import TFIMCKG.NewResults.Bootstrap.Pullback
public import TFIMCKG.NewResults.Currents.Contact
public import TFIMCKG.NewResults.Currents.Tori
public import TFIMCKG.NewResults.Transfer.Square

/-!
# A transverse sign on the doubled square

Appendix I.5.1, p. 113, L4678–4684. Swap sheets at the height seam
and reverse the width seam on both sheets. In the row transfer the
height doubles and the original width becomes transverse. This gives
the signed rectangle with exactly the same interaction on each copy.
-/

public section
namespace TFIMCKG

open SpatialGrid

/-- The first spatial seam changes the width coupling on every time slice. -/
theorem squareP_coupling (K g : ℝ) (n M : ℕ) :
    sheetSign (spatialSeam (R := CylinderVertex n n) (squareP (L := n))) *
      graphFKCoupling M (cylinderCoupling K K K) g =
        graphFKCoupling M (cylinderCoupling K (-K) K) g := by
  funext e
  rcases e with ⟨⟨i, j⟩ | ⟨i, j⟩, t⟩ | ⟨⟨i, j⟩, t⟩
  · by_cases hi : i.val + 1 = n <;>
      simp [sheetSign, spatialSeam, squareP, wrap, cylinderCoupling, graphFKCoupling,
        axialCoupling, hi, neg_div]
  · simp [sheetSign, spatialSeam, squareP, graphFKCoupling, cylinderCoupling]
  · simp [sheetSign, spatialSeam, graphFKCoupling]

/-- Doubling by the height seam works for any width seam strength,
in particular for the pullback of a negative seam. -/
theorem sheetPartition_transverseSwap_eq_exp {h : ℕ} (hh : 1 ≤ h)
    (K g X : ℝ) (M w : ℕ) :
    sheetPartition (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K X K) g) (transverseSwap w h M) 0 0 =
      Real.exp (cylinderLogZ K g K X M (h+h) w) := by
  have he : sheetPartition (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K X K) g) (transverseSwap w h M) 0 0 =
      (cylinderTransfer K g X w M ^ (h+h)).trace := by
    simpa only [zero_smul, add_zero, mul_zero, ite_self, Finset.sum_const_zero, cylinderTransfer]
      using sheetPartition_eq_trace_transverseSwap hh K g X M w 0 0
  rw [cylinderLogZ_eq_log_trace (by omega : 1 ≤ h+h), ← he,
    Real.exp_log (sheetPartition_pos _ _ _ _ _ _)]

/-- The two parts of (I.9) for the mesh. The ratio `R` compares one
rectangle to two independent squares. -/
theorem seamLoss_transverse_ratio (K g : ℝ) (M : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hK : 0 ≤ K) (hg : 0 < g) :
    let D := Real.exp (-seamLoss K g K M n n)
    let R := Real.exp (cylinderLogZ K g K K M (n+n) n) / Real.exp (cylinderLogZ K g K K M n n) ^ 2
    D ≤ R ∧ R * (1 - Real.exp (-seamLoss K g K M (n+n) n)) ≤ 1 - D ^ 2 := by
  dsimp only
  constructor
  · have ht := cylinderLogZ_twist_le_double hK hg M n hn
    rw [cylinderLogZ_swap K g K K M n (n+n)] at ht
    rw [sq, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
    linarith only [ht]
  · have hJ : 0 ≤ graphFKCoupling (V := CylinderVertex n n) M
        (cylinderCoupling (w := n) (h := n) K K K) g :=
      graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK)
    have hp := (sheetPartition_pullback (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      hJ (transverseSwap n n M) (spatialSeam squareP)).2
    dsimp only at hp
    rw [squareP_coupling, sheetPartition_transverseSwap_eq_exp hn,
      sheetPartition_transverseSwap_eq_exp hn] at hp
    rw [seamLoss, seamLoss, neg_sub, neg_sub, Real.exp_sub, Real.exp_sub,
      cylinderLogZ_swap K g K (-K) M n n]
    exact hp

/-- Equation (I.10) with the cover denominator retained in the first bound. -/
theorem seamLoss_transverse_chain (K g : ℝ) (M : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hK : 0 ≤ K) (hg : 0 < g) :
    let D := Real.exp (-seamLoss K g K M n n)
    let R := Real.exp (cylinderLogZ K g K K M (n+n) n) / Real.exp (cylinderLogZ K g K K M n n) ^ 2
    1 - Real.exp (-seamLoss K g K M (n+n) n) ≤ (1 - D ^ 2) / R ∧
      (1 - D ^ 2) / R ≤ 2 * (1 - D) / D := by
  intro D R
  obtain ⟨hDR, h⟩ := seamLoss_transverse_ratio K g M hn hK hg
  have hD : 0 < D := Real.exp_pos _
  have hR : 0 < R := hD.trans_le hDR
  have hd : D ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (seamLoss_nonneg hK hg hK M n n))
  refine ⟨(le_div_iff₀' hR).mpr h, div_le_div₀ ?_ ?_ hD hDR⟩
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr hd)
  · linarith only [sq_nonneg (1 - D)]

/-- Multiplicative comparison with the twist of the original square. -/
theorem seamLoss_transverse (K g : ℝ) (M : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hK : 0 ≤ K) (hg : 0 < g) :
    Real.exp (-seamLoss K g K M n n) * (1 - Real.exp (-seamLoss K g K M (n+n) n)) ≤
      1 - Real.exp (-seamLoss K g K M n n) ^ 2 := by
  obtain ⟨hDR, h⟩ := seamLoss_transverse_ratio K g M hn hK hg
  exact (mul_le_mul_of_nonneg_right hDR (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (seamLoss_nonneg hK hg hK M (n+n) n))))).trans h

end TFIMCKG
