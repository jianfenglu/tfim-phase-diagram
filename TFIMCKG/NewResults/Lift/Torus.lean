module

public import TFIMCKG.NewResults.Transfer.Lift
import Mathlib.Algebra.BigOperators.Fin

/-!
# A signed torus with a seam on each spatial axis

Appendix J.9.5, p. 142, L5422–5432. Cut the long direction into two equal
parts. Only the final crossing of the second part reverses a spin.
The short seam is unchanged on either part and may have any strength.
-/

public noncomputable section
namespace TFIMCKG

/-- The horizontal wrap bonds, on every time slice of the rectangle. -/
@[expose] def horizontalSwap (w h M : ℕ) :
    GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → Bool
  | .inl (.inl (i, _), _) => decide (i.val + 1 = w)
  | _ => false

/-- Twisting the horizontal seam leaves the vertical seam unchanged. -/
theorem horizontalSwap_coupling (K g Y : ℝ) (w h M : ℕ) :
    sheetSign (horizontalSwap w h M) * graphFKCoupling M (cylinderCoupling K K Y) g =
      graphFKCoupling M (cylinderCoupling K (-K) Y) g := by
  funext e
  rcases e with ⟨⟨i,j⟩ | ⟨i,j⟩, t⟩ | v
  · by_cases hi : i.val + 1 = w <;>
      simp [sheetSign, horizontalSwap, cylinderCoupling, graphFKCoupling, axialCoupling, hi, neg_div]
  · simp [sheetSign, horizontalSwap, graphFKCoupling, cylinderCoupling]
  · simp [sheetSign, horizontalSwap, graphFKCoupling]

variable {h w M : ℕ}

/-- The two bonds at a given height cross between the halves only at
the end of the base period. The second crossing picks up the minus sign. -/
private theorem signed_height_bonds (hh : 1 ≤ h) (j : Fin h) (K a : ℝ)
    (z : Fin (h+h) → Bool) :
    axialCoupling K (-K) (j.castAdd h) / a * spin (z (j.castAdd h)) *
        spin (z (finRotate (h+h) (j.castAdd h))) +
      axialCoupling K (-K) (Fin.natAdd h j) / a * spin (z (Fin.natAdd h j)) *
        spin (z (finRotate (h+h) (Fin.natAdd h j))) =
    K / a * spin (z (j.castAdd h)) *
        spin (if j.val + 1 = h then z (Fin.natAdd h (finRotate h j))
          else z ((finRotate h j).castAdd h)) +
      K / a * spin (z (Fin.natAdd h j)) *
        spin (if j.val + 1 = h then !(z ((finRotate h j).castAdd h))
          else z (Fin.natAdd h (finRotate h j))) := by
  have hl : j.val + 1 < h+h := lt_of_le_of_lt j.isLt (Nat.lt_add_of_pos_right hh)
  simp only [axialCoupling, Fin.val_castAdd, Fin.val_natAdd, hl.ne, Nat.add_assoc,
    Nat.add_right_inj, ↓reduceIte]
  by_cases hj : j.val + 1 = h
  · have h₁ : finRotate (h+h) (j.castAdd h) = Fin.natAdd h (finRotate h j) := by
      apply Fin.ext
      rw [finRotate_val_eq_mod, Fin.val_castAdd, Nat.mod_eq_of_lt hl, Fin.val_natAdd,
        finRotate_val_eq_mod, hj, Nat.mod_self, Nat.add_zero]
    have h₂ : finRotate (h+h) (Fin.natAdd h j) = (finRotate h j).castAdd h := by
      apply Fin.ext
      rw [finRotate_val_eq_mod, Fin.val_natAdd, Fin.val_castAdd, finRotate_val_eq_mod,
        Nat.add_assoc, hj, Nat.mod_self, Nat.mod_self]
    simp only [hj, ↓reduceIte, h₁, h₂, neg_div, neg_mul, spin_not, mul_neg]
  · have h' : j.val + 1 < h := lt_of_le_of_ne j.isLt hj
    have h₁ : finRotate (h+h) (j.castAdd h) = (finRotate h j).castAdd h := by
      apply Fin.ext
      rw [finRotate_val_eq_mod, Fin.val_castAdd, Fin.val_castAdd, finRotate_val_eq_mod,
        Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt h']
    have h₂ : finRotate (h+h) (Fin.natAdd h j) = Fin.natAdd h (finRotate h j) := by
      apply Fin.ext
      rw [finRotate_val_eq_mod, Fin.val_natAdd, Fin.val_natAdd, finRotate_val_eq_mod,
        Nat.add_assoc, Nat.mod_eq_of_lt (Nat.add_lt_add_left h' h), Nat.mod_eq_of_lt h']
    simp only [hj, ↓reduceIte, h₁, h₂]

/-- Splitting the doubled height identifies each individual signed weight,
including the arbitrary horizontal coupling on both sheets. -/
theorem disorderedIsingWeight_eq_signedLiftWeight_seam (K g X : ℝ) (hh : 1 ≤ h)
    (z : SpinConfig (GraphFKVertex (CylinderVertex w (h+h)) M)) :
    disorderedIsingWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K X (-K)) g) 0 z =
    signedLiftWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K X K) g) (transverseSwap w h M)
      (fun v => z ((v.1.1, v.1.2.castAdd h), v.2))
      (fun v => z ((v.1.1, Fin.natAdd h v.1.2), v.2)) := by
  simp only [disorderedIsingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one, fkSpinWeight, ← Real.exp_sum, signedLiftWeight]
  refine congrArg Real.exp ?_
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
  · rfl
  · have hc : axialCoupling K K j = K := ite_self K
    simp only [graphFKSrc, graphFKDst, graphFKCoupling, cylinderCoupling, cylinderSrc,
      cylinderDst, Sum.elim_inr, id_eq, transverseSwap, decide_eq_true_eq, hc]
    exact signed_height_bonds hh j K _ (fun k => z ((i,k),t))
  · rfl

/-- Signed doubling of the height, with the short seam pulled back to
both sheets. In particular, choosing `X = -K` gives the double twist. -/
theorem cylinderLogZ_eq_log_sum_signedLiftWeight_seam (K g X : ℝ) (M w : ℕ)
    {h : ℕ} (hh : 1 ≤ h) :
    cylinderLogZ K g X (-K) M w (h+h) =
      Real.log (∑ x, ∑ y, signedLiftWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (graphFKCoupling M (cylinderCoupling K X K) g) (transverseSwap w h M) x y) := by
  let split : SpinConfig (GraphFKVertex (CylinderVertex w (h+h)) M) ≃
      SpinConfig (GraphFKVertex (CylinderVertex w h) M) ×
      SpinConfig (GraphFKVertex (CylinderVertex w h) M) :=
    { toFun := fun z => (fun v => z ((v.1.1, v.1.2.castAdd h), v.2),
        fun v => z ((v.1.1, Fin.natAdd h v.1.2), v.2))
      invFun := fun p v => Fin.append (fun j => p.1 ((v.1.1,j), v.2))
        (fun j => p.2 ((v.1.1,j), v.2)) v.1.2
      left_inv := by
        intro z
        funext v
        exact congrFun (Fin.append_castAdd_natAdd (m := h) (n := h)
          (f := fun j => z ((v.1.1,j), v.2))) v.1.2
      right_inv := by
        intro p
        apply Prod.ext <;> funext v
        · exact Fin.append_left (fun j => p.1 ((v.1.1,j), v.2))
            (fun j => p.2 ((v.1.1,j), v.2)) v.1.2
        · exact Fin.append_right (fun j => p.1 ((v.1.1,j), v.2))
            (fun j => p.2 ((v.1.1,j), v.2)) v.1.2 }
  rw [cylinderLogZ, fieldLogZ, ← Fintype.sum_prod_type']
  exact congrArg Real.log (Fintype.sum_equiv split _ _
    (fun z => disorderedIsingWeight_eq_signedLiftWeight_seam K g X hh z))

end TFIMCKG
