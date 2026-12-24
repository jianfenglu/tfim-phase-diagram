module
public import TFIMCKG.DisorderedTorusBallChart
/-! The literal unordered nearest-neighbour bond finset of an open
square has degree at most four, including corners and singletons. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

private theorem disorderedFree_incident_other {N : ℕ} (x : Site N)
    (e : {e : SpinSpatialBond N .free // x∈e.1}) :
    ∃ y : Site N, e.1.1={x,y} ∧ adjacent .free x y=true := by
  let a := spinSpatialSrc e.1
  let b := spinSpatialDst e.1
  have hp : e.1.1={a,b} := fkSpatialEdgePair_unordered e.1
  have hx : x∈({a,b}:Finset _) := hp ▸ e.2
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  have ha : adjacent .free a b=true := simonSpatial_adjacent_of_bond _
  rcases hx with hx|hx
  · exact ⟨b,by simpa only [hx] using hp,by simpa only [hx] using ha⟩
  · refine ⟨a,by simpa only [hx,Finset.pair_comm] using hp,?_⟩
    simpa only [hx,adjacent,coordinateNeighbor,ne_comm,eq_comm,or_comm,and_comm,and_left_comm] using ha

def disorderedFreeDirection {N : ℕ} (x y : Site N) (t : Bool×Bool) : Prop :=
  if t.1 then
    x.1=y.1 ∧ (if t.2 then x.2.val+1=y.2.val else y.2.val+1=x.2.val)
  else
    x.2=y.2 ∧ (if t.2 then x.1.val+1=y.1.val else y.1.val+1=x.1.val)

private theorem disorderedFree_chip_direction {N : ℕ} {x y : Site N}
    (h : adjacent .free x y=true) :
    ∃ t : Bool×Bool,disorderedFreeDirection x y t := by
  simp only [adjacent,coordinateNeighbor,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h.2 with ⟨hEq,h|h⟩|⟨hEq,h|h⟩
  · exact ⟨(true,true),hEq,h⟩
  · exact ⟨(true,false),hEq,h⟩
  · exact ⟨(false,true),hEq,h⟩
  · exact ⟨(false,false),hEq,h⟩

theorem disorderedFreeSquare_degree {N : ℕ} (x : Site N) :
    Fintype.card {e : SpinSpatialBond N .free // x∈e.1}≤4 := by
  let D := {e : SpinSpatialBond N .free // x∈e.1}
  let y (e : D) := (disorderedFree_incident_other x e).choose
  have hPair (e : D) : e.1.1={x,y e} := (disorderedFree_incident_other x e).choose_spec.1
  let hDir (e : D) := disorderedFree_chip_direction (disorderedFree_incident_other x e).choose_spec.2
  let tag (e : D) : Bool×Bool := (hDir e).choose
  have hTag (e : D) : disorderedFreeDirection x (y e) (tag e) := (hDir e).choose_spec
  have hInj : Function.Injective tag := by
    intro e f heq
    have hF := hTag f
    have hE := hTag e
    rw [←heq] at hF
    have yh : y e=y f := by
      cases ht : tag e with
      | mk a b =>
        rw [ht] at hE hF
        cases a <;> cases b <;> simp only [disorderedFreeDirection,ite_true,Bool.false_eq_true,ite_false] at hE hF
        all_goals
          apply Prod.ext <;> apply Fin.ext <;>
            first | exact congrArg Fin.val (hE.1.symm.trans hF.1) | omega
    apply Subtype.ext
    apply Subtype.ext
    rw [hPair e,hPair f,yh]
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective tag hInj

end TFIMCKG
