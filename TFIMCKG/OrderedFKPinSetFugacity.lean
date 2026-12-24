module
public import TFIMCKG.OrderedFKWireQuotientExactCount
public import TFIMCKG.OrderedFKAllTrueClusterHit

/-! Old spatial pins may be collapsed first. The residual stronger
wired weighting then counts exactly the clusters that avoid the image
of the larger pin set, rather than counting old ghost rods repeatedly. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical BigOperators

variable {V E : Type*}

theorem orderedWireCollapse_unpinnedCount_image
    (s d : E→V) (a : E→Bool) (P Q : Set V) (hP : P.Nonempty) (hPQ : P⊆Q) :
    Nat.card (fkUnpinnedCluster s d a Q) =
      Nat.card (fkUnpinnedCluster (orderedWireCollapse P∘s) (orderedWireCollapse P∘d) a
        (orderedWireCollapse P '' Q)) := by
  let c := orderedWireCollapse P
  let sA := fkClusterSetoid s d a
  let sB := fkClusterSetoid (c∘s) (c∘d) a
  let A := fkUnpinnedCluster s d a Q
  let B := fkUnpinnedCluster (c∘s) (c∘d) a (c '' Q)
  obtain ⟨p,hp⟩ := hP
  have hRel (x y : V) : sB.r (c x) (c y) ↔ OrderedWiredConnected s d a P x y :=
    orderedWireCollapse_connected_iff s d a P ⟨p,hp⟩ x y
  have hit {x : V} : orderedFKHitsPin s d a P x → orderedFKHitsPin s d a Q x := by
    rintro ⟨y,hy,h⟩
    exact ⟨y,hPQ hy,h⟩
  have hAvoid {x : V} (h : ¬orderedFKHitsPin s d a Q x) (y : V) :
      sA.r x y ↔ sB.r (c x) (c y) := by
    rw [hRel]
    change fkIntrinsicConnected s d a x y ↔ OrderedWiredConnected s d a P x y
    unfold OrderedWiredConnected
    have hn := mt (hit (x:=x)) h
    simp only [hn,false_and,or_false]
  have hHit {x : V} :
      orderedFKHitsPin (c∘s) (c∘d) a (c '' Q) (c x) ↔ orderedFKHitsPin s d a Q x := by
    constructor
    · rintro ⟨z,⟨y,hy,rfl⟩,hc⟩
      rcases (hRel _ _).mp hc with H|H
      · exact ⟨y,hy,H⟩
      · exact hit H.1
    · rintro ⟨y,hy,H⟩
      exact ⟨c y,Set.mem_image_of_mem c hy,(hRel _ _).mpr (.inl H)⟩
  let rep (q : A) := Classical.choose (Quotient.exists_rep q.val)
  have hRep (q : A) : Quotient.mk sA (rep q)=q.val :=
    Classical.choose_spec (Quotient.exists_rep q.val)
  have hNa (q : A) : ¬orderedFKHitsPin s d a Q (rep q) := by
    rintro ⟨x,hx,h⟩
    exact q.property x hx ((Quotient.sound h).symm.trans (hRep q))
  let F (q : A) : B :=
    ⟨Quotient.mk sB (c (rep q)),fun y hy h=>hNa q
      (hHit.mp ⟨y,hy,Quotient.exact h.symm⟩)⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_,?_⟩)
  · intro q r he
    apply Subtype.ext
    calc
      q.val=Quotient.mk sA (rep q) := (hRep q).symm
      _=Quotient.mk sA (rep r) := Quotient.sound ((hAvoid (hNa q) _).mpr
          (Quotient.exact (congrArg Subtype.val he)))
      _=r.val := hRep r
  · intro q
    obtain ⟨z,hz⟩ := Quotient.exists_rep q.val
    obtain ⟨y,rfl⟩ := (orderedWireCollapse_surjective P ⟨p,hp⟩) z
    have H : ¬orderedFKHitsPin s d a Q y := by
      intro H
      obtain ⟨x,hx,hh⟩ := hHit.mpr H
      exact q.property x hx ((Quotient.sound hh).symm.trans hz)
    let r : A := ⟨Quotient.mk sA y,fun x hx hh=>H
      ⟨x,hx,Relation.EqvGen.symm _ _ (Quotient.exact hh)⟩⟩
    refine ⟨r,Subtype.ext ?_⟩
    have he : Quotient.mk sA (rep r)=Quotient.mk sA y := hRep r
    exact (Quotient.sound ((hAvoid (hNa r) _).mp (Quotient.exact he))).trans hz

end TFIMCKG
