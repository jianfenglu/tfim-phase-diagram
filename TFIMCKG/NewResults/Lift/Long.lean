module

public import TFIMCKG.NewResults.Lift.Torus
public import TFIMCKG.NewResults.Lift.TwoParts

/-!
# Winding components visit every level in a periodic direction

Appendix J.10.2–3, pp. 144–145, L5488–5504. A missing level permits
a consistent sheet labeling on the projection. Choosing the label
zero at the last level also makes every lifted seam contribution zero.
This proves the spanning property even for half-winding.
-/

public section
namespace TFIMCKG

/-- On a cyclic axis cut at `k`, the label changes only at the wrap.
The edge entering `k` is excluded. -/
private theorem cut_label_step {n : ℕ} (i k : Fin n) (hne : finRotate n i ≠ k) :
    decide (i.val < k.val) =
      (decide ((finRotate n i).val < k.val) ^^ decide (i.val + 1 = n)) := by
  have hv := Fin.val_ne_iff.mpr hne
  rw [finRotate_val_eq_mod] at hv ⊢
  by_cases hi : i.val + 1 = n
  · rw [hi, Nat.mod_self] at hv ⊢
    simp only [show ¬i.val < k.val by omega, show 0 < k.val by omega,
      decide_false, decide_true, Bool.xor_self]
  · rw [Nat.mod_eq_of_lt (show i.val + 1 < n by omega)] at hv ⊢
    rw [decide_eq_false hi, Bool.xor_false]
    exact decide_eq_decide.mpr (by omega)

variable {w h M : ℕ}
  {Q : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → Bool}
  {j : OddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q}

/-- A column missed by the component gives a horizontal sheet potential
which is constant in time. -/
theorem fkTwistCompatible_horizontalSwap_of_missing_level (k : Fin w)
    (hk : ¬ ∃ y, y.1.1 = k ∧ oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q y = j) :
    fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (horizontalSwap w h M)
      (partEdges (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q j)
      (fun v => decide (v.1.1.val < k.val)) := by
  intro e he
  have hn : (graphFKDst cylinderDst e).1.1 ≠ k :=
    fun h' => hk ⟨_,h',(partEdges_eq_true _ _ Q he).2⟩
  rcases e with ⟨u | v, t⟩ | v
  · exact cut_label_step u.1 k hn
  · exact (Bool.xor_false _).symm
  · exact (Bool.xor_false _).symm

/-- A row missed by the component gives a vertical sheet potential
which is constant in time. -/
theorem fkTwistCompatible_transverseSwap_of_missing_level (k : Fin h)
    (hk : ¬ ∃ y, y.1.2 = k ∧ oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q y = j) :
    fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (transverseSwap w h M)
      (partEdges (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q j)
      (fun v => decide (v.1.2.val < k.val)) := by
  intro e he
  have hn : (graphFKDst cylinderDst e).1.2 ≠ k :=
    fun h' => hk ⟨_,h',(partEdges_eq_true _ _ Q he).2⟩
  rcases e with ⟨u | v, t⟩ | v
  · exact (Bool.xor_false _).symm
  · exact cut_label_step v.2 k hn
  · exact (Bool.xor_false _).symm

/-- A component whose sheet labels cannot descend to the spatial rods
meets every height level, even without an even-degree assumption. -/
theorem visits_height_of_nonflat_projection
    (hn : ¬ ∃ c : CylinderVertex w h → Bool,
      fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (transverseSwap w h M)
        (partEdges (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q j) (fun v => c v.1)) :
    ∀ k : Fin h, ∃ y, y.1.2 = k ∧ oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q y = j := by
  intro k
  by_contra hk
  exact hn ⟨fun r => decide (r.2.val < k.val), fkTwistCompatible_transverseSwap_of_missing_level k hk⟩

/-- Nonzero horizontal winding forces all width levels. -/
theorem visits_width_of_horizontal_charge
    (hQ : binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ Q) = 0)
    (hj : partCharge (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q (horizontalSwap w h M) j ≠ 0) :
    ∀ k : Fin w, ∃ y, y.1.1 = k ∧ oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q y = j := by
  intro k
  by_contra hk
  exact hj ((fkTwistCompatible_iff_cycle _ _ _ _).mp
    ⟨_,fkTwistCompatible_horizontalSwap_of_missing_level k hk⟩ _ (partEdges_cycle _ _ Q hQ j) le_rfl)

/-- Nonzero vertical winding forces all height levels. -/
theorem visits_height_of_transverse_charge
    (hQ : binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ Q) = 0)
    (hj : partCharge (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q (transverseSwap w h M) j ≠ 0) :
    ∀ k : Fin h, ∃ y, y.1.2 = k ∧ oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q y = j := by
  apply visits_height_of_nonflat_projection
  rintro ⟨c,hc⟩
  exact hj ((fkTwistCompatible_iff_cycle _ _ _ _).mp ⟨_,hc⟩ _ (partEdges_cycle _ _ Q hQ j) le_rfl)

variable {x : SpinConfig (GraphFKVertex (CylinderVertex w h) M)}

/-- The missing-level potential is zero on every vertical wrap origin.
Independence of the labeling therefore forces the lifted charge to vanish. -/
theorem visits_height_of_lifted_charge
    (hQ : binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ Q) = 0)
    (hx : fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap w h M) Q x)
    (hj : partCharge (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q
      (liftedSeam (graphFKSrc cylinderSrc) (transverseSwap w h M) x) j ≠ 0) :
    ∀ k : Fin h, ∃ y, y.1.2 = k ∧ oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q y = j := by
  intro k
  by_contra hk
  have ht := fkTwistCompatible_transverseSwap_of_missing_level k hk
  have hc : fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap w h M) (partEdges (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q j) x := by
    intro e he
    have hs := (partEdges_eq_true _ _ Q he).1
    rw [partEdges, ite_eq_left hs] at he
    exact hx e he
  have hz : liftedSeam (graphFKSrc cylinderSrc) (transverseSwap w h M)
      (fun v => decide (v.1.2.val < k.val)) = fun _ => false := by
    funext e
    rcases e with ⟨u | ⟨i,l⟩, t⟩ | v
    · rfl
    · change (decide (l.val + 1 = h) && decide (l.val < k.val)) = false
      by_cases hl : l.val + 1 = h
      · rw [decide_eq_false (show ¬l.val < k.val by omega), Bool.and_false]
      · rw [decide_eq_false hl, Bool.false_and]
    · rfl
  apply hj
  rw [partCharge, liftedSeam_charge_eq _ _ _ (partEdges_cycle _ _ Q hQ j) le_rfl hc ht, hz]
  exact seamCharge_false _

/-- Every component selected by the nonzero lifted class spans at least
one full spatial circumference. -/
theorem carriesLift_visits_levels
    (hQ : binaryIncidence (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) (binaryBit ∘ Q) = 0)
    (hx : fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap w h M) Q x)
    (hj : carriesLift (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap w h M) (horizontalSwap w h M) Q x j) :
    (∀ k : Fin w, ∃ y, y.1.1 = k ∧ oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q y = j) ∨
    (∀ k : Fin h, ∃ y, y.1.2 = k ∧ oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q y = j) :=
  hj.elim (fun hv => Or.inr (visits_height_of_lifted_charge hQ hx hv))
    (fun hh => Or.inl (visits_width_of_horizontal_charge hQ hh))

end TFIMCKG
