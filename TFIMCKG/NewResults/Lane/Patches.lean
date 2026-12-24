module

public import TFIMCKG.NewResults.Lane.Window
public import TFIMCKG.NewResults.Lane.Forbid

/-!
# Two fixed physical targets of the initial parity graph

Appendix J.8.3, p. 136, L5314–5318. Clip the same connected
footprint to two bands, on opposite sides of the shifted cut.
Each target can include additional vertices of the footprint.
It is fixed before revealing the augmentation.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open Glue
open scoped Classical

variable {L M : ℕ} [NeZero L] (o : CylinderVertex L L) (i : Bool)
  (d : ℕ) (P : CylinderShape L L M)
  (X Y : Set (GraphFKVertex (CylinderVertex L L) M))

structure Targets : Prop where
  left : Across (axis o i) (axis o (!i)) d d (2*d) P X
  right : Across (axis o i) (axis o (!i)) d (L-3*d) (L-2*d) P Y
  covers : coversTargets X Y (mask cylinderSrc cylinderDst (clear o i) M)
  excludes : ∀ U : CylinderShape L L M, P ≤ U →
    FlatBoth (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap L L M) (horizontalSwap L L M) U →
    ¬ PortConnection (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) X Y
      (U ⊓ mask cylinderSrc cylinderDst (clear o i) M)

variable {d P X Y} {k : ℕ}
  {p q : GraphFKVertex (CylinderVertex L L) M}

theorem targets (hd : 1 ≤ d) (hL : 50*d ≤ L) (hk : k = 5*d ∨ k = 15*d)
    (hp : axis o i p.1 + 3*d ≤ k) (hq : k+2*d ≤ axis o i q.1)
    (h : Via (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P
      (Prod.fst ⁻¹' box (axis o i) (axis o (!i)) d (20*d) d (20*d)) p q) :
    ∃ X Y, Targets (shift o i k) i d P X Y := by
  let x := axis o i
  have hk' : k < L := by omega
  obtain ⟨C,hC,_,hqC,hc⟩ := h.footprint
  have ho : C ⊆ Prod.fst ⁻¹' clear o i := by
    intro v hv
    obtain ⟨_,h₁,_,h₂⟩ := hC hv
    exact ⟨by omega,by omega⟩
  have hs := ((axis_grid o i).unit M).mono ho
  let X := C ∩ {v | k+d ≤ x v.1 ∧ x v.1 ≤ k+2*d}
  let Y := C ∩ {v | k-3*d ≤ x v.1 ∧ x v.1 ≤ k-2*d}
  have hX (v) (hv : v ∈ X) : v.1 ∈ box (axis (shift o i k) i)
      (axis (shift o i k) (!i)) d (2*d) d (20*d) := by
    have hx : k+d ≤ axis o i v.1 ∧ axis o i v.1 ≤ k+2*d := hv.2
    simp only [box,Set.mem_ofPred_eq,axis_shift o i k hk',other_axis,ite_eq_right (by omega :
      ¬ axis o i v.1 < k)]
    exact ⟨by omega,by omega,(hC hv.1).2.2⟩
  have hY (v) (hv : v ∈ Y) : v.1 ∈ box (axis (shift o i k) i)
      (axis (shift o i k) (!i)) (L-3*d) (L-2*d) d (20*d) := by
    have hx : k-3*d ≤ axis o i v.1 ∧ axis o i v.1 ≤ k-2*d := hv.2
    simp only [box,Set.mem_ofPred_eq,axis_shift o i k hk',other_axis,ite_eq_left (by omega :
      axis o i v.1 < k)]
    exact ⟨by omega,by omega,(hC hv.1).2.2⟩
  refine ⟨X,Y,?_,?_,?_,?_⟩
  · obtain ⟨u,v,hu,hv,he⟩ := (hc _ hqC).clip hs (l := k+d) (r := k+2*d)
      (by dsimp; omega) (by omega) hq
    simp only [Function.comp_apply] at hu hv
    refine ⟨u,v,?_,?_,he.mono fun w hw => ⟨hw,hX w hw⟩⟩ <;>
      rw [axis_shift o i k hk'] <;> split <;> omega
  · obtain ⟨u,v,hu,hv,he⟩ := (hc _ hqC).clip hs (l := k-3*d) (r := k-2*d)
      (by dsimp; omega) (by omega) (by dsimp; omega)
    simp only [Function.comp_apply] at hu hv
    refine ⟨u,v,?_,?_,he.mono fun w hw => ⟨hw,hY w hw⟩⟩ <;>
      rw [axis_shift o i k hk'] <;> split <;> omega
  · intro z hz t
    have hz' : z ∈ clear (shift o i k) i := by
      rcases hz with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
      · obtain ⟨_,h₁,_,h₂⟩ := hX v hv
        exact ⟨by omega,by omega⟩
      obtain ⟨_,h₁,_,h₂⟩ := hY v hv
      exact ⟨by omega,by omega⟩
    exact decide_eq_true ⟨hz',hz'⟩
  rintro U hPU hF ⟨u,hu,v,hv,he⟩
  have hp' : k ≤ axis o i u.1 := (Nat.le_add_right ..).trans hu.2.1
  have hv' : axis o i v.1 ≤ k-2*d := hv.2.2
  apply forbid o i hk' hp' (by omega : axis o i v.1 < k) hF _ he
  exact (((hc u hu.1).symm.trans (hc v hv.1)).enlarge ho
    (fun e _ _ he => Bool.le_iff_imp.mp (hPU e) he)).path

end TFIMCKG.Lane
