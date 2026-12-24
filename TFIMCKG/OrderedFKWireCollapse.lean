module
public import TFIMCKG.OrderedWiredAllTrueFinite

/-! A literal finite wiring quotient. Pins at different times or
spatial boundary sites are represented by one vertex. Edges between
pins become loops, and neither the count of free clusters nor the
wired relation sees their open bits. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type*}

abbrev OrderedWireQuotientVertex (P : Set V) := {x : V // x∉P} ⊕ Unit

def orderedWireCollapse (P : Set V) (x : V) : OrderedWireQuotientVertex P :=
  if h : x∉P then .inl ⟨x,h⟩ else .inr ()

def OrderedWiredConnected (s d : E→V) (a : E→Bool) (P : Set V) (x y : V) : Prop :=
  fkIntrinsicConnected s d a x y ∨ (orderedFKHitsPin s d a P x ∧ orderedFKHitsPin s d a P y)

theorem orderedWiredConnected_equivalence (s d : E→V) (a : E→Bool) (P : Set V) :
    Equivalence (OrderedWiredConnected s d a P) := by
  have ht {x y : V} (hxy : fkIntrinsicConnected s d a x y)
      (hy : orderedFKHitsPin s d a P y) : orderedFKHitsPin s d a P x := by
    obtain ⟨z,hz,hyz⟩ := hy
    exact ⟨z,hz,Relation.EqvGen.trans _ _ _ hxy hyz⟩
  refine ⟨fun _=>.inl (Relation.EqvGen.refl _),?_,?_⟩
  · rintro x y (h|⟨hx,hy⟩)
    · exact .inl (Relation.EqvGen.symm _ _ h)
    · exact .inr ⟨hy,hx⟩
  · rintro x y z (hxy|⟨hx,hy⟩) (hyz|⟨hy',hz⟩)
    · exact .inl (Relation.EqvGen.trans _ _ _ hxy hyz)
    · exact .inr ⟨ht hxy hy',hz⟩
    · exact .inr ⟨hx,ht (Relation.EqvGen.symm _ _ hyz) hy⟩
    · exact .inr ⟨hx,hz⟩

theorem orderedWireCollapsed_eq_iff (P : Set V) (x y : V) :
    orderedWireCollapse P x=orderedWireCollapse P y ↔ x=y ∨ (x∈P ∧ y∈P) := by
  by_cases hx : x∈P <;> by_cases hy : y∈P <;> simp [orderedWireCollapse,hx,hy]
  all_goals (intro h; subst y; contradiction)

theorem orderedWireCollapse_connected_iff (s d : E→V) (a : E→Bool)
    (P : Set V) (hP : P.Nonempty) (x y : V) :
    fkIntrinsicConnected (orderedWireCollapse P∘s) (orderedWireCollapse P∘d) a
      (orderedWireCollapse P x) (orderedWireCollapse P y) ↔ OrderedWiredConnected s d a P x y := by
  let c := orderedWireCollapse P
  let p := Classical.choose hP
  have hp : p∈P := Classical.choose_spec hP
  let lift : OrderedWireQuotientVertex P→V := Sum.elim Subtype.val (fun _=>p)
  have hsplit (z : V) : OrderedWiredConnected s d a P (lift (c z)) z := by
    by_cases hz : z∈P
    · have h : lift (c z)=p := by simp [lift,c,orderedWireCollapse,hz]
      rw [h]
      exact .inr ⟨⟨p,hp,Relation.EqvGen.refl _⟩,⟨z,hz,Relation.EqvGen.refl _⟩⟩
    · have h : lift (c z)=z := by simp [lift,c,orderedWireCollapse,hz]
      rw [h]
      exact .inl (Relation.EqvGen.refl _)
  have he := orderedWiredConnected_equivalence s d a P
  have hLift {u v : OrderedWireQuotientVertex P}
      (h : fkIntrinsicConnected (c∘s) (c∘d) a u v) :
      OrderedWiredConnected s d a P (lift u) (lift v) := by
    induction h with
    | rel u v h =>
      obtain ⟨e,he',rfl,rfl⟩ := h
      exact he.trans (hsplit (s e)) (he.trans
        (.inl (Relation.EqvGen.rel _ _ ⟨e,he',rfl,rfl⟩)) (he.symm (hsplit (d e))))
    | refl z => exact he.refl _
    | symm _ _ _ ih => exact he.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact he.trans ih₁ ih₂
  have hMap {x y : V} (h : fkIntrinsicConnected s d a x y) :
      fkIntrinsicConnected (c∘s) (c∘d) a (c x) (c y) := by
    induction h with
    | rel _ _ h =>
      obtain ⟨e,he',rfl,rfl⟩ := h
      exact Relation.EqvGen.rel _ _ ⟨e,he',rfl,rfl⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  constructor
  · intro h
    exact he.trans (he.symm (hsplit x)) (he.trans (hLift h) (hsplit y))
  · rintro (h|⟨hx,hy⟩)
    · exact hMap h
    · obtain ⟨u,hu,hxu⟩ := hx
      obtain ⟨v,hv,hyv⟩ := hy
      have hEq : c u=c v := (orderedWireCollapsed_eq_iff P u v).mpr (.inr ⟨hu,hv⟩)
      apply Relation.EqvGen.trans _ _ _ (hMap hxu)
      rw [hEq]
      exact Relation.EqvGen.symm _ _ (hMap hyv)

theorem orderedCollapsed_remove_loops (s d : E→V) (a b : E→Bool)
    (hab : ∀ e,s e≠d e→a e=b e) (x y : V) :
    fkIntrinsicConnected s d a x y ↔ fkIntrinsicConnected s d b x y := by
  have hAux {u v : E→Bool} (huv : ∀ e,s e≠d e→u e=v e)
      (h : fkIntrinsicConnected s d u x y) : fkIntrinsicConnected s d v x y := by
    induction h with
    | rel _ _ h =>
      obtain ⟨e,he,rfl,rfl⟩ := h
      by_cases hsd : s e=d e
      · rw [hsd]; exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ ⟨e,(huv e hsd) ▸ he,rfl,rfl⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  exact ⟨hAux hab,hAux (fun e hsd=>(hab e hsd).symm)⟩

/-- Dummy edges joining pinned points can be changed arbitrarily.
This is pointwise and refers to the literal quotient relation. -/
theorem orderedWiredConnected_pinned_edges_irrelevant
    (s d : E→V) (a b : E→Bool) (P : Set V) (hP : P.Nonempty)
    (hab : ∀ e, ¬(s e∈P ∧ d e∈P) → a e=b e) (x y : V) :
    OrderedWiredConnected s d a P x y ↔ OrderedWiredConnected s d b P x y := by
  rw [←orderedWireCollapse_connected_iff s d a P hP x y,
    ←orderedWireCollapse_connected_iff s d b P hP x y]
  apply orderedCollapsed_remove_loops
  intro e he
  exact hab e (fun hp=>he ((orderedWireCollapsed_eq_iff P _ _).mpr (.inr hp)))

theorem orderedFKHitsPin_iff_wired_anchor (s d : E→V) (a : E→Bool)
    (P : Set V) (x p : V) (hp : p∈P) :
    orderedFKHitsPin s d a P x ↔ OrderedWiredConnected s d a P x p := by
  exact ⟨fun h=>.inr ⟨h,p,hp,Relation.EqvGen.refl _⟩,
    fun h=>h.elim (fun hc=>⟨p,hp,hc⟩) And.left⟩

/-- The wires only affect hit classes; all unpinned intrinsic classes
are described by the same wired quotient's non-wall vertices. -/
theorem orderedFKHitsPin_pinned_edges_irrelevant
    (s d : E→V) (a b : E→Bool) (P : Set V) (hP : P.Nonempty)
    (hab : ∀ e, ¬(s e∈P ∧ d e∈P) → a e=b e) (x : V) :
    orderedFKHitsPin s d a P x ↔ orderedFKHitsPin s d b P x := by
  obtain ⟨p,hp⟩ := hP
  rw [orderedFKHitsPin_iff_wired_anchor s d a P x p hp,
    orderedFKHitsPin_iff_wired_anchor s d b P x p hp]
  exact orderedWiredConnected_pinned_edges_irrelevant s d a b P ⟨p,hp⟩ hab x p


theorem orderedFKConnected_of_noPinHit_pinned_edges_iff
    (s d : E→V) (a b : E→Bool) (P : Set V) (hP : P.Nonempty)
    (hab : ∀ e, ¬(s e∈P ∧ d e∈P)→a e=b e) (x y : V)
    (hn : ¬orderedFKHitsPin s d a P x) :
    fkIntrinsicConnected s d a x y ↔ fkIntrinsicConnected s d b x y := by
  have hn' : ¬orderedFKHitsPin s d b P x :=
    fun H=>hn ((orderedFKHitsPin_pinned_edges_irrelevant s d a b P hP hab x).mpr H)
  have he := orderedWiredConnected_pinned_edges_irrelevant s d a b P hP hab x y
  unfold OrderedWiredConnected at he
  simpa only [hn,hn',false_and,or_false] using he

theorem orderedFKUnpinnedCluster_card_pinned_edges_irrelevant
    (s d : E→V) (a b : E→Bool) (P : Set V) (hP : P.Nonempty)
    (hab : ∀ e, ¬(s e∈P ∧ d e∈P)→a e=b e) :
    Nat.card (fkUnpinnedCluster s d a P)=Nat.card (fkUnpinnedCluster s d b P) := by
  let A := fkUnpinnedCluster s d a P
  let B := fkUnpinnedCluster s d b P
  let sA := fkClusterSetoid s d a
  let sB := fkClusterSetoid s d b
  let rep (q : A) := Classical.choose (Quotient.exists_rep q.val)
  have hrep (q : A) : Quotient.mk sA (rep q)=q.val :=
    Classical.choose_spec (Quotient.exists_rep q.val)
  have hNa (q : A) : ¬orderedFKHitsPin s d a P (rep q) := by
    rintro ⟨x,hx,h⟩
    exact q.property x hx ((Quotient.sound h).symm.trans (hrep q))
  have hN (v : V) : orderedFKHitsPin s d a P v ↔ orderedFKHitsPin s d b P v :=
    orderedFKHitsPin_pinned_edges_irrelevant s d a b P hP hab v
  let F (q : A) : B :=
    ⟨Quotient.mk sB (rep q),fun x hx he=>hNa q ((hN _).mpr
      ⟨x,hx,Relation.EqvGen.symm _ _ (Quotient.exact he)⟩)⟩
  have hR (q : A) (y : V) : fkIntrinsicConnected s d a (rep q) y ↔
      fkIntrinsicConnected s d b (rep q) y :=
    orderedFKConnected_of_noPinHit_pinned_edges_iff s d a b P hP hab _ _ (hNa q)
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_,?_⟩)
  · intro q r he
    apply Subtype.ext
    calc
      q.val = Quotient.mk sA (rep q) := (hrep q).symm
      _ = Quotient.mk sA (rep r) := Quotient.sound ((hR _ _).mpr (Quotient.exact (congrArg Subtype.val he)))
      _ = r.val := hrep r
  · intro q
    obtain ⟨y,hy⟩ := Quotient.exists_rep q.val
    have hnb : ¬orderedFKHitsPin s d b P y := by
      rintro ⟨x,hx,hh⟩
      exact q.property x hx ((Quotient.sound hh).symm.trans hy)
    let r : A := ⟨Quotient.mk sA y,fun x hx hh=>hnb ((hN y).mp
      ⟨x,hx,Relation.EqvGen.symm _ _ (Quotient.exact hh)⟩)⟩
    refine ⟨r,Subtype.ext ?_⟩
    have he : Quotient.mk sA (rep r)=Quotient.mk sA y := hrep r
    exact (Quotient.sound ((hR r y).mp (Quotient.exact he))).trans hy

/-- BG's conventional one exterior cluster changes the total fugacity
by the single constant factor 2. The physical finite law may use the
unpinned count, because that fixed factor cancels in normalization. -/
theorem orderedCollapsed_clusterCount_add_one
    {W G : Type*} [Fintype W] (s d : G→W) (a : G→Bool) (p : W) :
    Nat.card (fkUnpinnedCluster s d a ({p}:Set W))+1 =
      Nat.card (Quotient (fkClusterSetoid s d a)) := by
  let Q := Quotient (fkClusterSetoid s d a)
  let q : Q := Quotient.mk _ p
  let U := fkUnpinnedCluster s d a ({p}:Set W)
  let V' := {x : Q // x≠q}
  have he (r : Q) : (∀ x∈({p}:Set W), Quotient.mk (fkClusterSetoid s d a) x≠r) ↔ r≠q := by
    simp [q,eq_comm]
  let f : U≃V' := Equiv.subtypeEquiv (Equiv.refl Q) he
  let _ : Finite V' := by dsimp [V']; infer_instance
  let _ : Finite U := Finite.of_injective f f.injective
  have hC : Nat.card (Quotient (fkClusterSetoid s d a))=Nat.card (V'⊕Unit) :=
    Nat.card_congr (Equiv.optionSubtypeNe q |>.symm.trans (Equiv.optionEquivSumPUnit V'))
  rw [hC,Nat.card_sum,Nat.card_congr f,(Nat.card_unique (α:=Unit))]

end TFIMCKG
