module

public import TFIMCKG.NewResults.Charge.Strict
public import TFIMCKG.NewResults.Currents.Pressure
public import TFIMCKG.NewResults.Bootstrap.Transverse
public import TFIMCKG.NewResults.Packing.Flip
public import TFIMCKG.NewResults.Transfer.Target

/-!
# Square comparison with both seams

Appendix I.6.1, I.7.1, L4736–4757 and L4772–4785. Rotation identifies
the two single signs. Positivity in the odd sector holds even when the
transverse seam has a negative coupling. It compares the double sign to
a single sign without needing a subsequence of nearly flat spectra.
-/

public section
namespace TFIMCKG
open SpatialGrid

theorem seamLoss_nonneg_of_transfer {K : ℝ} (hK : 0 ≤ K) (g X : ℝ)
    (M w : ℕ) {h : ℕ} (hh : 1 ≤ h) : 0 ≤ seamLoss K g X M w h := by
  obtain ⟨S⟩ := exists_cylinderSpectrum hK g X w M
  have hp := S.oddMass_nonneg (reverseColumn_involutive w M)
    (cylinderTransfer_power_reverse K g X) h
  rw [S.oddMass_eq hh] at hp
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),zero_mul] at hp
  have ht := nonneg_of_mul_nonneg_left hp
    (add_pos_of_pos_of_nonneg zero_lt_one (S.mass_nonneg h))
  exact neg_nonpos.mp (Real.exp_le_one_iff.mp (sub_nonneg.mp ht))

private theorem horizontal_xor (K g : ℝ) (M n : ℕ) :
    sheetSign (fun e => spatialSeam (R := CylinderVertex n n) (squareP (L := n)) e ^^
      transverseSwap n n M e) *
        graphFKCoupling M (cylinderCoupling K K K) g =
      graphFKCoupling M (cylinderCoupling K (-K) (-K)) g := by
  rw [← transverseSwap_coupling, ← squareP_coupling, ← mul_assoc]
  congr 1
  funext e
  simp only [sheetSign, Pi.mul_apply]
  split_ifs <;> grind

theorem square_coverRatio (K g : ℝ) (M n : ℕ) [NeZero n] :
    (square n).coverRatio (fun _ => K) g M squareP = Real.exp (-coverLoss K g M n n) := by
  have hd : (square n).dst = cylinderDst := by funext e; cases e <;> rfl
  have he : (cylinderCoupling K K K : CylinderEdge n n → ℝ) = fun _ => K := by
    funext e
    cases e <;> simp [cylinderCoupling,axialCoupling]
  have hq : spatialSeam (R := CylinderVertex n n) squareQ = transverseSwap n n M := by
    funext e
    rcases e with ⟨⟨i,j⟩ | ⟨i,j⟩,t⟩ | ⟨⟨i,j⟩,t⟩ <;> rfl
  rw [coverRatio, square_axes, square_fieldLogZ,hd,← he,hq]
  change sheetPartition (graphFKSrc cylinderSrc) _ _ _ _ _ / _ = _
  rw [sheetPartition_transverseSwap_eq_exp (show 1 ≤ n from NeZero.one_le),coverLoss,neg_sub,
    cylinderLogZ_swap K g K K M (n+n) n,Real.exp_sub]
theorem square_opposite {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g)
    (M n k : ℕ) [NeZero n] :
    let x := Real.exp (-seamLoss K g K M n n)
    let z := Real.exp (cylinderLogZ K g (-K) (-K) M n n - cylinderLogZ K g K K M n n)
    x^2 ≤ z ∧ z ≤ x ∧
    ((1-z)/4*((1-x-x+z)/4)-2*(1-x)^(k+1))*Real.exp (-4*g*(↑(2*k+1 : ℕ) : ℝ)) ≤
      Real.exp (-coverLoss K g M n n) - x := by
  have hd : (square n).dst = cylinderDst := by funext e; cases e <;> rfl
  have he : (cylinderCoupling K K K : CylinderEdge n n → ℝ) = fun _ => K := by
    funext e
    cases e <;> simp [cylinderCoupling,axialCoupling]
  have hq : spatialSeam (R := CylinderVertex n n) squareQ = transverseSwap n n M := by
    funext e
    rcases e with ⟨⟨i,j⟩ | ⟨i,j⟩,t⟩ | ⟨⟨i,j⟩,t⟩ <;> rfl
  let D := fun r => signedRatio (graphFKSrc src) (graphFKDst (square n).dst)
    (graphFKCoupling M (fun _ => K) g) (spatialSeam r)
  have hx : D squareP = Real.exp (-seamLoss K g K M n n) := by
    unfold D signedRatio
    rw [hd,← he,squareP_coupling,seamLoss,neg_sub,cylinderLogZ_swap K g K (-K)]
    rfl
  have hy : D squareQ = Real.exp (-seamLoss K g K M n n) := by
    unfold D signedRatio
    rw [hd,← he,hq,transverseSwap_coupling,seamLoss,neg_sub]
    rfl
  have hz : D (fun e => squareP e ^^ squareQ e) =
      Real.exp (cylinderLogZ K g (-K) (-K) M n n - cylinderLogZ K g K K M n n) := by
    unfold D signedRatio
    rw [hd,← he,spatialSeam_xor,hq,horizontal_xor]
    rfl
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [sq,← hz]
    have hp := signedRatio_supermul (graphFKSrc src) (graphFKDst (square n).dst)
      (graphFKCoupling M (fun _ => K) g)
      (graphFKCoupling_nonneg _ _ _ hg (fun _ => hK)) (spatialSeam squareP) (spatialSeam squareQ)
    rw [← hx]
    convert hp using 2
    · exact hx.trans hy.symm
    · rw [spatialSeam_xor]
      rfl
  · rw [Real.exp_le_exp,seamLoss,cylinderLogZ_swap K g K (-K)]
    have h := seamLoss_nonneg_of_transfer hK g (-K) M n (show 1 ≤ n from NeZero.one_le)
    unfold seamLoss at h
    linarith only [h]
  · have hu := (square_periods n).opposite hg (K := fun _ => K) (fun _ => hK) M k
    dsimp only at hu
    unfold D at hx hy hz
    rw [hx,hy,hz,square_coverRatio,sub_add_cancel] at hu
    exact hu

end TFIMCKG
