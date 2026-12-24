module

public import TFIMCKG.NewResults.Transfer.Seam
public import TFIMCKG.NewResults.Charge.Fourier

/-!
# Moving the free ends of a cylinder

Appendix J.2.3, p. 120, L4901–4904. Rotating the first coordinate
takes any prescribed cut to the terminal seam. It preserves the time
bonds and the transverse twist at every mesh size.
-/

@[expose] public noncomputable section
namespace TFIMCKG

/-- All forward horizontal bonds from column `i`, at every height and time. -/
def horizontalCut {w h M : ℕ} (i : Fin w) :
    GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → Bool
  | .inl (.inl (x,_),_) => decide (x = i)
  | _ => false

private theorem fieldLogZ_zero_reindex {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {s d : E → V} {J J' : E → ℝ} (v : V ≃ V) (e : E ≃ E)
    (hs : ∀ a, s (e a) = v (s a)) (hd : ∀ a, d (e a) = v (d a))
    (hJ : ∀ a, J a = J' (e a)) : fieldLogZ s d J 0 = fieldLogZ s d J' 0 := by
  rw [fieldLogZ, fieldLogZ]
  refine congrArg Real.log (Fintype.sum_equiv (v.arrowCongr (Equiv.refl Bool)) _ _ fun z => ?_)
  simp only [disorderedIsingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one, fkSpinWeight]
  refine Fintype.prod_equiv e _ _ fun a => ?_
  simp only [hJ a, hs a, hd a, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.symm_apply_apply, Equiv.refl_apply]

/-- Cutting column `i` gives the free cylinder for any transverse seam strength. -/
theorem fieldLogZ_horizontalCut (K g Y : ℝ) (M w h : ℕ) (i : Fin w) :
    fieldLogZ (graphFKSrc (cylinderSrc (h := h))) (graphFKDst cylinderDst)
      (fun e => if horizontalCut i e then 0 else graphFKCoupling M (cylinderCoupling K K Y) g e)
      0 = cylinderLogZ K g 0 Y M w h := by
  cases w with
  | zero => exact i.elim0
  | succ n =>
    let p := Equiv.addRight (Fin.last n - i)
    have hi : p i = Fin.last n := by
      change i + (Fin.last n - i) = _
      rw [add_comm i, sub_add_cancel]
    have hp (x) : (p x).val + 1 = n+1 ↔ x = i := by
      rw [Nat.succ_inj]
      change (p x).val = (Fin.last n).val ↔ _
      rw [← Fin.ext_iff, ← hi, p.injective.eq_iff]
    have hr (x) : finRotate (n+1) (p x) = p (finRotate (n+1) x) := by
      rw [finRotate_apply, finRotate_apply]
      exact add_right_comm x (Fin.last n - i) 1
    let v := Equiv.prodCongr p (Equiv.refl (Fin h))
    let t := Equiv.refl (Fin (M+1))
    let ev := Equiv.prodCongr v t
    let ee := Equiv.sumCongr (Equiv.prodCongr (Equiv.sumCongr v v) t) ev
    rw [cylinderLogZ]
    refine fieldLogZ_zero_reindex ev ee ?_ ?_ ?_
    · rintro (⟨⟨x,y⟩ | ⟨x,y⟩,u⟩ | ⟨⟨x,y⟩,u⟩) <;> rfl
    · rintro (⟨⟨x,y⟩ | ⟨x,y⟩,u⟩ | ⟨⟨x,y⟩,u⟩)
      · change ((finRotate (n+1) (p x),y),u) = ((p (finRotate (n+1) x),y),u)
        rw [hr]
      · rfl
      · rfl
    · rintro (⟨⟨x,y⟩ | ⟨x,y⟩,u⟩ | ⟨⟨x,y⟩,u⟩)
      · change (if decide (x = i) then 0 else axialCoupling K K x / _) =
          axialCoupling K 0 (p x) / _
        simp only [axialCoupling, hp, ite_self]
        by_cases hxi : x = i <;> simp [hxi]
      · rfl
      · rfl

/-- Every horizontal cut has the same transverse signed ratio as the free cylinder. -/
theorem signedRatio_horizontalCut (K g : ℝ) (M w h : ℕ) (i : Fin w) :
    signedRatio (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (fun e => if horizontalCut i e then 0 else graphFKCoupling M (cylinderCoupling K K K) g e)
      (transverseSwap w h M) = Real.exp (-seamLoss K g 0 M w h) := by
  have htw : sheetSign (transverseSwap w h M) *
      (fun e => if horizontalCut i e then 0 else graphFKCoupling M (cylinderCoupling K K K) g e) =
      (fun e => if horizontalCut i e then 0 else graphFKCoupling M (cylinderCoupling K K (-K)) g e) := by
    funext e
    rw [Pi.mul_apply, mul_ite, mul_zero, ← Pi.mul_apply, transverseSwap_coupling]
  rw [signedRatio, htw, fieldLogZ_horizontalCut, fieldLogZ_horizontalCut, seamLoss, neg_sub]

end TFIMCKG
