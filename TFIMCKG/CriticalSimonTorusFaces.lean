module
public import TFIMCKG.CriticalSimonTorusEmbedding
/-! The actual crossing-edge index of a periodic space-time shell, including
one spatial face edge per time slice and no spurious temporal crossings. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def simonTorusFaceBond {r L : ℕ} (h : 2*r+3 ≤ L) (e : CriticalSquareExit r) :
    SpinSpatialBond L .periodic :=
  ⟨{criticalTorusInner h (criticalExitInner r e),criticalTorusFace h e},
    Finset.mem_image.mpr ⟨(_, _),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,criticalTorusFaces_adjacent h e⟩,rfl⟩⟩

def simonTorusFaceEdge {r L : ℕ} (h : 2*r+3 ≤ L) (n : ℕ)
    (p : CriticalSquareExit r × Fin (n+1)) : FKTrotterEdge L n .periodic :=
  .inl (simonTorusFaceBond h p.1,p.2)

private theorem simonFaceBond_oriented {r L : ℕ} (h : 2*r+3 ≤ L) (e : CriticalSquareExit r) :
    let f := simonTorusFaceBond h e
    let x := criticalTorusInner h (criticalExitInner r e)
    let y := criticalTorusFace h e
    (spinSpatialSrc f = x ∧ spinSpatialDst f = y) ∨
      (spinSpatialSrc f = y ∧ spinSpatialDst f = x) := by
  intro f x y
  have he : f.val = ({x,y} : Finset (Site L)) := rfl
  have hpair : ({spinSpatialSrc f,spinSpatialDst f} : Finset (Site L)) = {x,y} :=
    (fkSpatialEdgePair_unordered f).symm.trans he
  have h₁ : spinSpatialSrc f = x ∨ spinSpatialSrc f = y := by
    have hm : spinSpatialSrc f ∈ ({spinSpatialSrc f,spinSpatialDst f} : Finset (Site L)) := by simp
    rwa [hpair,Finset.mem_insert,Finset.mem_singleton] at hm
  have h₂ : spinSpatialDst f = x ∨ spinSpatialDst f = y := by
    have hm : spinSpatialDst f ∈ ({spinSpatialSrc f,spinSpatialDst f} : Finset (Site L)) := by simp
    rwa [hpair,Finset.mem_insert,Finset.mem_singleton] at hm
  have hn : spinSpatialSrc f ≠ spinSpatialDst f :=
    (fkSpatialEdge_ends f).choose_spec.choose_spec.1
  rcases h₁ with u|u <;> rcases h₂ with v|v
  · exact (hn (u.trans v.symm)).elim
  · exact Or.inl ⟨u,v⟩
  · exact Or.inr ⟨u,v⟩
  · exact (hn (u.trans v.symm)).elim

theorem simonTorusFaceEdge_ends {r L : ℕ} (h : 2*r+3 ≤ L) (n : ℕ)
    (p : CriticalSquareExit r × Fin (n+1)) :
    let A := Set.range (simonTorusInnerVertex h n)
    let e := simonTorusFaceEdge h n p
    simonInner fkTrotterSrc fkTrotterDst A e =
      simonTorusInnerVertex h n (criticalExitInner r p.1,p.2) ∧
    simonOuter fkTrotterSrc fkTrotterDst A e = (criticalTorusFace h p.1,p.2) := by
  intro A e
  let x := criticalTorusInner h (criticalExitInner r p.1)
  let y := criticalTorusFace h p.1
  have hx : (x,p.2) ∈ A := ⟨(criticalExitInner r p.1,p.2),rfl⟩
  have hy : (y,p.2) ∉ A := fun hb =>
    criticalTorusFaces_outside h p.1 ((simonTorusInnerVertex_mem h n _).mp hb)
  have he : (fkTrotterSrc e = (x,p.2) ∧ fkTrotterDst e = (y,p.2)) ∨
      (fkTrotterSrc e = (y,p.2) ∧ fkTrotterDst e = (x,p.2)) := by
    rcases simonFaceBond_oriented h p.1 with ⟨hs,hd⟩|⟨hs,hd⟩
    · exact Or.inl ⟨Prod.ext hs rfl,Prod.ext hd rfl⟩
    · exact Or.inr ⟨Prod.ext hs rfl,Prod.ext hd rfl⟩
  change simonInner fkTrotterSrc fkTrotterDst A e = (x,p.2) ∧
    simonOuter fkTrotterSrc fkTrotterDst A e = (y,p.2)
  rcases he with ⟨hs,hd⟩|⟨hs,hd⟩ <;> simp [simonInner,simonOuter,hs,hd,hx,hy]

def simonTorusFaceEdgeCrossing {r L : ℕ} (h : 2*r+3 ≤ L) (n : ℕ)
    (p : CriticalSquareExit r × Fin (n+1)) :
    SimonCrossingEdge (fkTrotterSrc (L:=L) (M:=n) (b:=.periodic)) fkTrotterDst
      (Set.range (simonTorusInnerVertex h n)) :=
  ⟨simonTorusFaceEdge h n p,by
    unfold simonCrossing
    rw [(simonTorusFaceEdge_ends h n p).1,(simonTorusFaceEdge_ends h n p).2]
    exact ⟨⟨_,rfl⟩,fun hp => criticalTorusFaces_outside h p.1
      ((simonTorusInnerVertex_mem h n _).mp hp)⟩⟩

set_option maxHeartbeats 900000 in
theorem simonTorusFaceEdgeCrossing_bijective {r L : ℕ} (h : 2*r+3 ≤ L) (n : ℕ) :
    Function.Bijective (simonTorusFaceEdgeCrossing h n) := by
  let A := Set.range (simonTorusInnerVertex h n)
  constructor
  · intro p q he
    have hev : simonTorusFaceEdge h n p = simonTorusFaceEdge h n q := congrArg Subtype.val he
    have hi := (simonTorusFaceEdge_ends h n p).1.symm.trans
      ((congrArg (simonInner fkTrotterSrc fkTrotterDst A) hev).trans (simonTorusFaceEdge_ends h n q).1)
    have ho := (simonTorusFaceEdge_ends h n p).2.symm.trans
      ((congrArg (simonOuter fkTrotterSrc fkTrotterDst A) hev).trans (simonTorusFaceEdge_ends h n q).2)
    have ht := (simonTorusInnerVertex h n).injective hi
    have hfi : criticalExitInner r p.1 = criticalExitInner r q.1 := congrArg Prod.fst ht
    have hfo : criticalTorusFace h p.1 = criticalTorusFace h q.1 := congrArg Prod.fst ho
    obtain ⟨z,_,hz⟩ := criticalTorusFaces_complete h (criticalExitInner r p.1) (criticalTorusFace h p.1)
      (criticalTorusFaces_outside h p.1) (criticalTorusFaces_adjacent h p.1)
    exact Prod.ext ((hz p.1 ⟨rfl,rfl⟩).trans (hz q.1 ⟨hfi.symm,hfo.symm⟩).symm)
      (congrArg (fun z : Site (2*r+1) × Fin (n+1) => z.2) ht)
  · rintro ⟨f,hf⟩
    rcases f with ⟨f,t⟩|⟨v,t⟩
    · let u := spinSpatialSrc f
      let v := spinSpatialDst f
      have hAdj : adjacent .periodic u v = true := simonSpatial_adjacent_of_bond f
      have hPair : f.val = ({u,v} : Finset (Site L)) := fkSpatialEdgePair_unordered f
      have hinside (x : Site L) : (x,t) ∈ A ↔ x ∈ criticalTorusInside h :=
        simonTorusInnerVertex_mem h n (x,t)
      by_cases hu : u ∈ criticalTorusInside h
      · have huA := (hinside u).mpr hu
        have hv : v ∉ criticalTorusInside h := fun hh => hf.2 (by
          have hMem : fkTrotterSrc (.inl (f,t)) ∈ A := huA
          rw [simonOuter_eq_dst _ _ _ _ hMem]
          exact (hinside v).mpr hh)
        obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hu
        have hadj : adjacent .periodic (criticalTorusInner h x) v = true := by
          rwa [hx]
        obtain ⟨e,he,_⟩ := criticalTorusFaces_complete h x v hv hadj
        refine ⟨(e,t),Subtype.ext (congrArg (fun g => Sum.inl (g,t)) (Subtype.ext ?_))⟩
        change ({criticalTorusInner h (criticalExitInner r e),criticalTorusFace h e} : Finset (Site L)) = f.val
        rw [he.1,he.2,hx,hPair]
      · have huA : (u,t) ∉ A := fun hp => hu ((hinside u).mp hp)
        have hv : v ∈ criticalTorusInside h := (hinside v).mp (by
          have hh := hf.1
          have hMem : fkTrotterSrc (.inl (f,t)) ∉ A := huA
          rwa [simonInner_eq_dst _ _ _ _ hMem] at hh)
        obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hv
        have hadj : adjacent .periodic (criticalTorusInner h x) u = true := by
          rw [hx]
          simpa only [adjacent,ne_comm,coordinateNeighbor,eq_comm,or_comm,and_comm,and_left_comm] using hAdj
        obtain ⟨e,he,_⟩ := criticalTorusFaces_complete h x u hu hadj
        refine ⟨(e,t),Subtype.ext (congrArg (fun g => Sum.inl (g,t)) (Subtype.ext ?_))⟩
        change ({criticalTorusInner h (criticalExitInner r e),criticalTorusFace h e} : Finset (Site L)) = f.val
        rw [he.1,he.2,hx,hPair,Finset.pair_comm]
    · exfalso
      have he : (v,t) ∈ A ↔ (v,t+1) ∈ A :=
        (simonTorusInnerVertex_mem h n (v,t)).trans (simonTorusInnerVertex_mem h n (v,t+1)).symm
      by_cases ht : (v,t) ∈ A
      · have hmem : (v,t+1) ∈ A := he.mp ht
        apply hf.2
        have hMem : fkTrotterSrc (b:=.periodic) (.inr (v,t)) ∈ A := ht
        rwa [simonOuter_eq_dst _ _ _ _ hMem]
      · apply ht
        apply he.mpr
        have hh := hf.1
        have hMem : fkTrotterSrc (b:=.periodic) (.inr (v,t)) ∉ A := ht
        rwa [simonInner_eq_dst _ _ _ _ hMem] at hh

end TFIMCKG
