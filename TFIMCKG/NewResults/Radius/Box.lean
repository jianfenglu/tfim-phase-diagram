module

public import TFIMCKG.NewResults.Annulus.Bias
public import TFIMCKG.NewResults.Local.Exit

/-!
# Finite-radius obstructions to confinement

Appendix J.9.4, L5400. To keep all components of a donor in its
shell it is enough to exclude two physical connections. One goes
out from the inner disk, the other out beyond the outer disk.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Fin.NatCast

variable {w n M r s : ℕ} (z : CylinderVertex w n)

theorem centeredBox_mono {r s : ℕ} (h : r ≤ s) : centeredBox z r ⊆ centeredBox z s := by
  intro v hv
  obtain ⟨h₁,h₂⟩ := hv
  exact ⟨by omega,by omega⟩

private theorem away_middle [NeZero n] (x y : Fin n) (hn : 4*r+4 ≤ n)
    (h : (y-x).val ≤ r ∨ n < (y-x).val + r) :
    y ≠ x + ((n/2 : ℕ) : Fin n) ∧ finRotate n y ≠ x + ((n/2 : ℕ) : Fin n) ∧
      finRotate n (x + ((n/2 : ℕ) : Fin n)) ≠ y := by
  have hu : ((n/2 : ℕ) : Fin n).val = n/2 := by
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have he (a : Fin n) : (a + 1).val = (a.val + 1) % n :=
    by rw [← finRotate_apply,finRotate_val_eq_mod]
  refine ⟨fun ht => ?_,fun ht => ?_,fun ht => ?_⟩
  · rw [ht,add_sub_cancel_left,hu] at h
    omega
  · have ht' := congrArg (fun a => (a-x).val) ht
    simp only [finRotate_apply,add_sub_cancel_left,show y + 1 - x = y - x + 1 by abel,
      he,hu] at ht'
    by_cases ha : (y-x).val+1 < n
    · rw [Nat.mod_eq_of_lt ha] at ht'
      omega
    rw [show (y-x).val+1 = n by omega,Nat.mod_self] at ht'
    omega
  rw [← ht,finRotate_apply,add_assoc,add_sub_cancel_left,he,hu,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem centeredBox_outer [NeZero w] [NeZero n] (hw : 4*r+4 ≤ w) (hn : 4*r+4 ≤ n)
    {a} (ha : a ∈ centeredBox z r) : OuterFree z a :=
  ⟨(away_middle _ _ hw ha.1).1,away_middle _ _ hn ha.2⟩

/-- A parity component from the first disk reaches outside the second. -/
def boxExit (r s : ℕ) (Q : CylinderMeshEdge w n M → Bool) : Prop :=
  ∃ x y, x.1 ∈ centeredBox z r ∧ y.1 ∉ centeredBox z s ∧
    fkIntrinsicConnected (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q x y

variable {z} {Q : CylinderMeshEdge w n M → Bool}

theorem boxExit.mono {r' s' : ℕ} (h : boxExit z r s Q) (hr : r ≤ r') (hs : s' ≤ s) :
    boxExit z r' s' Q := by
  obtain ⟨x,y,hx,hy,hc⟩ := h
  exact ⟨x,y,centeredBox_mono z hr hx,fun h => hy (centeredBox_mono z hs h),hc⟩

theorem donorConfined_of_no_boxExit {a b : ℕ}
    (hi : ¬ boxExit z r a Q) (ho : ¬ boxExit z b s Q) :
    donorConfined (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (ringEdges M z a b) (Prod.fst ⁻¹' (centeredBox z s \ centeredBox z r)) Q := by
  let C := oddPart (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) Q
  let f (v) := decide (∃ u, u.1 ∈ centeredBox z b \ centeredBox z a ∧ C v = C u)
  refine ⟨f,fun v hv => ?_,fun e he => ?_,fun e he => ?_⟩
  · obtain ⟨u,hu,h⟩ := of_decide_eq_true hv
    exact ⟨by_contra fun h' => ho ⟨u,v,hu.1,h',Quotient.exact h.symm⟩,
      fun h' => hi ⟨v,u,h',hu.2,Quotient.exact h⟩⟩
  · exact ⟨decide_eq_true ⟨_,he.1,rfl⟩,decide_eq_true ⟨_,he.2,rfl⟩⟩
  simp only [f,C,oddPart_edge _ _ _ he]

end TFIMCKG
