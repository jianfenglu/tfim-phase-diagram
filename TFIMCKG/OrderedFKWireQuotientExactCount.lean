module
public import TFIMCKG.OrderedFKWireCollapse

/-! The cluster fugacity of literal finite all-plus wiring matches the
intrinsic cluster count on the actual collapsed graph minus its one
pinned class. All physical crossing bonds remain in the graph. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type*}

theorem orderedWireCollapse_surjective (P : Set V) (hP : P.Nonempty) :
    Function.Surjective (orderedWireCollapse P) := by
  obtain ⟨p,hp⟩ := hP
  rintro (⟨x,hx⟩|⟨⟩)
  · exact ⟨x,by simp [orderedWireCollapse,hx]⟩
  · exact ⟨p,by simp [orderedWireCollapse,hp]⟩

theorem orderedWireCollapse_unpinnedCount
    (s d : E→V) (a : E→Bool) (P : Set V) (hP : P.Nonempty) :
    Nat.card (fkUnpinnedCluster s d a P) =
      Nat.card (fkUnpinnedCluster (orderedWireCollapse P∘s) (orderedWireCollapse P∘d) a
        ({Sum.inr ()}:Set (OrderedWireQuotientVertex P))) := by
  let c := orderedWireCollapse P
  let W := OrderedWireQuotientVertex P
  let sA := fkClusterSetoid s d a
  let sB := fkClusterSetoid (c∘s) (c∘d) a
  let A := fkUnpinnedCluster s d a P
  let B := fkUnpinnedCluster (c∘s) (c∘d) a ({Sum.inr ()}:Set W)
  let rep (q : A) := Classical.choose (Quotient.exists_rep q.val)
  have hrep (q : A) : Quotient.mk sA (rep q)=q.val :=
    Classical.choose_spec (Quotient.exists_rep q.val)
  have hNa (q : A) : ¬orderedFKHitsPin s d a P (rep q) := by
    rintro ⟨x,hx,h⟩
    exact q.property x hx ((Quotient.sound h).symm.trans (hrep q))
  obtain ⟨p,hp⟩ := hP
  have hc (x : V) (hx : x∈P) : c x=.inr () := by simp [c,orderedWireCollapse,hx]
  have hconn (x y : V) : sB.r (c x) (c y) ↔ OrderedWiredConnected s d a P x y :=
    orderedWireCollapse_connected_iff s d a P ⟨p,hp⟩ x y
  have hNB (x : V) : sB.r (c x) (.inr ()) ↔ orderedFKHitsPin s d a P x := by
    rw [←hc p hp,hconn,orderedFKHitsPin_iff_wired_anchor s d a P x p hp]
  let F (q : A) : B :=
    ⟨Quotient.mk sB (c (rep q)),fun y hy h=>by
      have hy' : y=.inr () := hy
      exact hNa q ((hNB _).mp (Quotient.exact (h.symm.trans (congrArg (Quotient.mk sB) hy'))))⟩
  have hR (q : A) (y : V) : sA.r (rep q) y ↔ sB.r (c (rep q)) (c y) := by
    rw [hconn]
    unfold OrderedWiredConnected
    simp only [hNa q,false_and,or_false]
    rfl
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_,?_⟩)
  · intro q r he
    apply Subtype.ext
    calc
      q.val = Quotient.mk sA (rep q) := (hrep q).symm
      _ = Quotient.mk sA (rep r) := Quotient.sound ((hR _ _).mpr (Quotient.exact (congrArg Subtype.val he)))
      _ = r.val := hrep r
  · intro q
    obtain ⟨z,hz⟩ := Quotient.exists_rep q.val
    obtain ⟨y,rfl⟩ := (orderedWireCollapse_surjective P ⟨p,hp⟩) z
    have hna : ¬orderedFKHitsPin s d a P y := by
      intro h
      exact q.property (.inr ()) rfl ((Quotient.sound ((hNB _).mpr h)).symm.trans hz)
    let r : A := ⟨Quotient.mk sA y,fun x hx hh=>hna
      ⟨x,hx,Relation.EqvGen.symm _ _ (Quotient.exact hh)⟩⟩
    refine ⟨r,Subtype.ext ?_⟩
    have he : Quotient.mk sA (rep r)=Quotient.mk sA y := hrep r
    exact (Quotient.sound ((hR r y).mp (Quotient.exact he))).trans hz

theorem orderedWireCollapse_fugacityFactor [Fintype V]
    (s d : E→V) (a : E→Bool) (P : Set V) (hP : P.Nonempty) :
    (2:ℝ)^Nat.card (Quotient (fkClusterSetoid (orderedWireCollapse P∘s) (orderedWireCollapse P∘d) a))
      = 2*(2:ℝ)^Nat.card (fkUnpinnedCluster s d a P) := by
  let _ : Fintype (OrderedWireQuotientVertex P) := Fintype.ofFinite _
  rw [←orderedCollapsed_clusterCount_add_one (orderedWireCollapse P∘s) (orderedWireCollapse P∘d) a (.inr ()),
    ←orderedWireCollapse_unpinnedCount s d a P hP,pow_succ,mul_comm]

end TFIMCKG
