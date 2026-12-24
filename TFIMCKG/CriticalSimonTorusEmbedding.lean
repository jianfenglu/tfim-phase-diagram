module
public import TFIMCKG.CriticalSimonInduced
public import TFIMCKG.CriticalTorusFaces
/-! The inner square times the entire time circle is an induced copy of
the genuine free Trotter graph on the periodic ambient graph. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

private theorem mkSpinBond_mem {L : ℕ} {b : Boundary} {x y : Site L}
    (h : adjacent b x y = true) : ({x,y} : Finset (Site L)) ∈ bonds L b :=
  Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem simonSpatial_adjacent_of_bond {L : ℕ} {b : Boundary} (e : SpinSpatialBond L b) :
    adjacent b (spinSpatialSrc e) (spinSpatialDst e) = true := by
  obtain ⟨⟨x,y⟩,ha₀,hxy⟩ := Finset.mem_image.mp e.property
  change ({x,y} : Finset (Site L)) = e.val at hxy
  have ha : adjacent b x y = true := (Finset.mem_filter.mp ha₀).2
  have he := hxy.trans (fkSpatialEdgePair_unordered e)
  have hx : x = spinSpatialSrc e ∨ x = spinSpatialDst e := by
    have hm : x ∈ ({x,y} : Finset (Site L)) := by simp
    rwa [he,Finset.mem_insert,Finset.mem_singleton] at hm
  have hy : y = spinSpatialSrc e ∨ y = spinSpatialDst e := by
    have hm : y ∈ ({x,y} : Finset (Site L)) := by simp
    rwa [he,Finset.mem_insert,Finset.mem_singleton] at hm
  have hn : x ≠ y := by
    intro hh
    subst y
    simp [adjacent] at ha
  rcases hx with h₁|h₁ <;> rcases hy with h₂|h₂
  · exact (hn (h₁.trans h₂.symm)).elim
  · simpa only [h₁,h₂] using ha
  · have hb : adjacent b y x = true := by
      simpa only [adjacent,ne_comm,coordinateNeighbor,eq_comm,or_comm,and_comm,and_left_comm] using ha
    simpa only [h₁,h₂] using hb
  · exact (hn (h₁.trans h₂.symm)).elim

def simonTorusInnerBond {r L : ℕ} (h : 2*r+3 ≤ L) :
    SpinSpatialBond (2*r+1) .free ↪ SpinSpatialBond L .periodic where
  toFun e := ⟨e.val.map (criticalTorusInner h),by
    rw [fkSpatialEdgePair_unordered e,Finset.map_insert,Finset.map_singleton]
    apply mkSpinBond_mem
    rw [criticalTorusInner_induced]
    exact simonSpatial_adjacent_of_bond e⟩
  inj' _ _ e := Subtype.ext (Finset.map_injective _ (congrArg Subtype.val e))

theorem simonTorusInnerBond_incidence {r L : ℕ} (h : 2*r+3 ≤ L) (e : SpinSpatialBond (2*r+1) .free) :
    let f := criticalTorusInner h
    let q := simonTorusInnerBond h e
    (f (spinSpatialSrc e) = spinSpatialSrc q ∧ f (spinSpatialDst e) = spinSpatialDst q) ∨
      (f (spinSpatialSrc e) = spinSpatialDst q ∧ f (spinSpatialDst e) = spinSpatialSrc q) := by
  intro f q
  have he : ({f (spinSpatialSrc e),f (spinSpatialDst e)} : Finset (Site L)) =
      {spinSpatialSrc q,spinSpatialDst q} := by
    trans e.val.map f
    · rw [fkSpatialEdgePair_unordered e,Finset.map_insert,Finset.map_singleton];rfl
    · exact fkSpatialEdgePair_unordered q
  have hA : f (spinSpatialSrc e) = spinSpatialSrc q ∨ f (spinSpatialSrc e) = spinSpatialDst q := by
    have hm : f (spinSpatialSrc e) ∈ ({f (spinSpatialSrc e),f (spinSpatialDst e)} : Finset (Site L)) := by simp
    rwa [he,Finset.mem_insert,Finset.mem_singleton] at hm
  have hB : f (spinSpatialDst e) = spinSpatialSrc q ∨ f (spinSpatialDst e) = spinSpatialDst q := by
    have hm : f (spinSpatialDst e) ∈ ({f (spinSpatialSrc e),f (spinSpatialDst e)} : Finset (Site L)) := by simp
    rwa [he,Finset.mem_insert,Finset.mem_singleton] at hm
  have hn : f (spinSpatialSrc e) ≠ f (spinSpatialDst e) :=
    fun h => (fkSpatialEdge_ends e).choose_spec.choose_spec.1 (f.injective h)
  rcases hA with u|u <;> rcases hB with v|v
  · exact (hn (u.trans v.symm)).elim
  · exact Or.inl ⟨u,v⟩
  · exact Or.inr ⟨u,v⟩
  · exact (hn (u.trans v.symm)).elim

def simonTorusInnerVertex {r L : ℕ} (h : 2*r+3 ≤ L) (n : ℕ) :
    FKTrotterVertex (2*r+1) n ↪ FKTrotterVertex L n :=
  (criticalTorusInner h).prodMap (Function.Embedding.refl _)

def simonTorusInnerEdge {r L : ℕ} (h : 2*r+3 ≤ L) (n : ℕ) :
    FKTrotterEdge (2*r+1) n .free ↪ FKTrotterEdge L n .periodic :=
  ((simonTorusInnerBond h).prodMap (Function.Embedding.refl _)).sumMap (simonTorusInnerVertex h n)

theorem simonTorusInner_mem {r L : ℕ} (h : 2*r+3 ≤ L) (z : Site L) :
    z ∈ Set.range (criticalTorusInner h) ↔ z ∈ criticalTorusInside h := by
  simp [criticalTorusInside]

theorem simonTorusInnerVertex_mem {r L : ℕ} (h : 2*r+3 ≤ L) (n : ℕ) (v : FKTrotterVertex L n) :
    v ∈ Set.range (simonTorusInnerVertex h n) ↔ v.1 ∈ criticalTorusInside h := by
  rw [← simonTorusInner_mem h]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.1,rfl⟩
  · rintro ⟨x,hx⟩
    exact ⟨(x,v.2),Prod.ext hx rfl⟩

theorem simonTorusInnerEdge_incidence {r L : ℕ} (h : 2*r+3 ≤ L) (n : ℕ)
    (e : FKTrotterEdge (2*r+1) n .free) :
    let a := simonTorusInnerVertex h n
    let j := simonTorusInnerEdge h n e
    (a (fkTrotterSrc e) = fkTrotterSrc j ∧ a (fkTrotterDst e) = fkTrotterDst j) ∨
    (a (fkTrotterSrc e) = fkTrotterDst j ∧ a (fkTrotterDst e) = fkTrotterSrc j) := by
  intro a j
  rcases e with ⟨e,t⟩|⟨x,t⟩
  · rcases simonTorusInnerBond_incidence h e with ⟨hs,hd⟩|⟨hs,hd⟩
    · exact Or.inl ⟨Prod.ext hs rfl,Prod.ext hd rfl⟩
    · exact Or.inr ⟨Prod.ext hs rfl,Prod.ext hd rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

theorem simonTorusInnerEdge_range {r L : ℕ} (h : 2*r+3 ≤ L) (n : ℕ)
    (e : FKTrotterEdge L n .periodic) :
    e ∈ Set.range (simonTorusInnerEdge h n) ↔
      fkTrotterSrc e ∈ Set.range (simonTorusInnerVertex h n) ∧
      fkTrotterDst e ∈ Set.range (simonTorusInnerVertex h n) := by
  constructor
  · rintro ⟨e,rfl⟩
    rcases simonTorusInnerEdge_incidence h n e with ⟨hs,hd⟩|⟨hs,hd⟩
    · exact ⟨⟨_,hs⟩,⟨_,hd⟩⟩
    · exact ⟨⟨_,hd⟩,⟨_,hs⟩⟩
  · rcases e with ⟨e,t⟩|⟨x,t⟩
    · rintro ⟨⟨⟨u,i⟩,hu⟩,⟨⟨v,j⟩,hv⟩⟩
      have h₁ : criticalTorusInner h u = spinSpatialSrc e := congrArg Prod.fst hu
      have h₂ : criticalTorusInner h v = spinSpatialDst e := congrArg Prod.fst hv
      have ha : adjacent .free u v = true := by
        rw [← criticalTorusInner_induced h,h₁,h₂]
        exact simonSpatial_adjacent_of_bond e
      let e₀ : SpinSpatialBond (2*r+1) .free := ⟨{u,v},mkSpinBond_mem ha⟩
      refine ⟨.inl (e₀,t),congrArg (fun e => Sum.inl (e,t)) ?_⟩
      apply Subtype.ext
      change ({u,v} : Finset (Site (2*r+1))).map (criticalTorusInner h) = e.val
      rw [Finset.map_insert,Finset.map_singleton,h₁,h₂]
      exact (fkSpatialEdgePair_unordered e).symm
    · rintro ⟨⟨⟨u,i⟩,hu⟩,_⟩
      have h₁ : criticalTorusInner h u = x := congrArg Prod.fst hu
      exact ⟨.inr (u,t), congrArg Sum.inr (Prod.ext h₁ rfl)⟩

theorem simonTorusInner_connection {r L : ℕ} (h : 2*r+3 ≤ L) (n : ℕ) (K g : ℝ)
    (x y : FKTrotterVertex (2*r+1) n) :
    let a := simonTorusInnerVertex h n
    let J := fkTrotterCoupling (L:=L) (M:=n) (b:=.periodic) K g
    fkConnectionProb fkTrotterSrc fkTrotterDst
      (simonInsideWeight fkTrotterSrc fkTrotterDst (Set.range a) J) (a x) (a y) =
      fkConnectionProb fkTrotterSrc fkTrotterDst (fkTrotterCoupling (b:=.free) K g) x y := by
  intro a J
  exact fkConnectionProb_inducedEmbedding a (simonTorusInnerEdge h n)
    fkTrotterSrc fkTrotterDst fkTrotterSrc fkTrotterDst _ J
    (by rintro (⟨e,t⟩|⟨e,t⟩) <;> rfl)
    (simonTorusInnerEdge_incidence h n) (simonTorusInnerEdge_range h n) x y

end TFIMCKG
