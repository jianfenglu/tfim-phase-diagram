module

public import TFIMCKG.NewResults.Seams.Rows
public import TFIMCKG.NewResults.Seams.Passage

/-!
# A passage in the first parity graph

Appendix J.8.2, L5305–5310. Absence of a passage forces the switch
already in the first parity graph. The probability bound uses no
other conditioning. It holds before any FK augmentation.
-/

public noncomputable section
namespace TFIMCKG
open Filter Finset
open scoped Classical

theorem cycleMass_no_seamPassage_le {V E : Type} [Fintype E] [Fintype V] [DecidableEq V]
    [inst : DecidableEq E] (s d : E → V) {J : E → ℝ} (hJ : 0 ≤ J) {A B : Set E}
    (hab : Disjoint A B) :
    orderedMeasuredEventMass (cycleMass s d J) (fun P => ¬ SeamPassage s d A B P) /
      (∑ P, cycleMass s d J P) ≤ Real.exp (-bondSeamInteraction s d J A B) := by
  rw [Subsingleton.elim inst (fun a b => Classical.propDecidable (a = b))]
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  refine le_trans ?_ (cycleMass_self_switch_le s d J A B hJ hab)
  refine div_le_div_of_nonneg_right ?_ (sum_cycleMass_pos s d J).le
  unfold orderedMeasuredEventMass
  refine sum_le_sum fun P _ => ?_
  by_cases h : binaryIncidence s d (binaryBit ∘ P) = 0
  · split
    next hp =>
      rw [ite_eq_left (seamMovable_of_not_seamPassage s d hab h le_rfl hp)]
    exact ite_nonneg (cycleMass_nonneg s d J hJ P) le_rfl
  simp [cycleMass,h]

theorem square_no_seamPassage_le {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (M : ℕ)
    {L d : ℕ} (hd : 1 ≤ d) (hdl : d < L) :
    let s := graphFKSrc (M := M) (cylinderSrc (w := L) (h := L))
    let t := graphFKDst (M := M) (cylinderDst (w := L) (h := L))
    let J := graphFKCoupling (V := CylinderVertex L L) M (cylinderCoupling (w := L) (h := L) K K K) g
    orderedMeasuredEventMass (cycleMass s t J) (fun P =>
      ¬ SeamPassage s t (horizontalRowSeam L L M d) (horizontalRowSeam L L M L) P) /
      (∑ P, cycleMass s t J P) ≤ Real.exp (-seamDeletionInteraction K g M L d) := by
  intro s t J
  rw [← bondSeamInteraction_square K g M hd hdl]
  exact cycleMass_no_seamPassage_le s t
    (graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK))
    (horizontalRowSeam_disjoint _ _ _ hdl.ne)

/-- The probability of no interior passage can be made arbitrarily
small at one fixed positive fraction of the side length. -/
theorem critical_seamPassage_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) {ε : ℝ} (hε : 0 < ε) :
    let K := tfimThermalCriticalCoupling g
    ∃ A : ℕ, 5 ≤ A ∧ ∀ L : ℕ, A ≤ L → ∀ᶠ M in atTop,
      let s := graphFKSrc (M := M) (cylinderSrc (w := L) (h := L))
      let t := graphFKDst (M := M) (cylinderDst (w := L) (h := L))
      let J := graphFKCoupling (V := CylinderVertex L L) M (cylinderCoupling (w := L) (h := L) K K K) g
      orderedMeasuredEventMass (cycleMass s t J) (fun P =>
        ¬ SeamPassage s t (horizontalRowSeam L L M (L/A)) (horizontalRowSeam L L M L) P) /
        (∑ P, cycleMass s t J P) < ε := by
  intro K
  obtain ⟨A,hA,hs⟩ := critical_seam_switch_cost_of_inputs hBG g hg hε
  refine ⟨A,hA,fun L hL => ?_⟩
  have hd : 1 ≤ L/A := Nat.div_pos hL (by omega)
  have hdl : L/A < L := Nat.div_lt_self (by omega) (by omega)
  filter_upwards [hs _ hd] with M hM
  exact (square_no_seamPassage_le (tfim_thermalCriticalCoupling_pos hg.le).le hg M hd hdl).trans_lt
    (hM L (Nat.mul_div_le L A))

end TFIMCKG
