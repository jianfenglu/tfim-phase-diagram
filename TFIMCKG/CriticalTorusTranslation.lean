module
public import TFIMCKG.CriticalMeshSimonSum
public import TFIMCKG.CriticalOuterBonds

/-! Exact space and time translations of the finite periodic Trotter torus. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

def criticalSiteTranslate {L : ℕ} [NeZero L] (a : Site L) : Site L ≃ Site L :=
  Equiv.prodCongr (Equiv.addRight a.1) (Equiv.addRight a.2)

private theorem periodicStep_iff {L : ℕ} [NeZero L] (i j : Fin L) :
    (i.val+1)%L = j.val ↔ i+1 = j := by
  rw [Fin.ext_iff,Fin.val_add,Fin.val_one',Nat.add_mod_mod]

private theorem periodicCoordinateTranslate {L : ℕ} [NeZero L] (i j a : Fin L) :
    coordinateNeighbor .periodic (i+a) (j+a) = coordinateNeighbor .periodic i j := by
  unfold coordinateNeighbor
  simp only [periodicStep_iff]
  rw [show i+a+1 = i+1+a by ac_rfl, show j+a+1 = j+1+a by ac_rfl]
  simp only [add_right_cancel_iff]

theorem criticalSiteTranslate_adjacent {L : ℕ} [NeZero L] (a x y : Site L) :
    adjacent .periodic (criticalSiteTranslate a x) (criticalSiteTranslate a y) =
      adjacent .periodic x y := by
  have hn : (criticalSiteTranslate a x ≠ criticalSiteTranslate a y) ↔ x ≠ y :=
    not_congr (criticalSiteTranslate a).injective.eq_iff
  change (decide (criticalSiteTranslate a x ≠ criticalSiteTranslate a y) &&
     ((decide (x.1+a.1=y.1+a.1) && coordinateNeighbor .periodic (x.2+a.2) (y.2+a.2)) ||
      (decide (x.2+a.2=y.2+a.2) && coordinateNeighbor .periodic (x.1+a.1) (y.1+a.1)))) = _
  simp only [hn,add_right_cancel_iff,periodicCoordinateTranslate]
  rfl

theorem criticalTranslatedBond_iff {L : ℕ} [NeZero L] (a : Site L)
    (b : Finset (Site L)) :
    (criticalSiteTranslate a).finsetCongr b ∈ bonds L .periodic ↔ b ∈ bonds L .periodic := by
  constructor
  · intro hb
    obtain ⟨⟨x,y⟩, hp, he⟩ := Finset.mem_image.mp hb
    let f := criticalSiteTranslate a
    let u := f.symm x
    let v := f.symm y
    have hu : f u = x := f.apply_symm_apply x
    have hv : f v = y := f.apply_symm_apply y
    change ({x,y} : Finset (Site L)) = f.finsetCongr b at he
    have hm : f.finsetCongr ({u,v} : Finset (Site L)) = f.finsetCongr b := by
      change ({u,v} : Finset (Site L)).map f.toEmbedding = _
      rw [Finset.map_insert,Finset.map_singleton]
      change ({f u,f v} : Finset (Site L)) = _
      rwa [hu,hv]
    rw [← f.finsetCongr.injective hm]
    refine Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    rw [←criticalSiteTranslate_adjacent a u v,hu,hv]
    exact (Finset.mem_filter.mp hp).2
  · intro hb
    obtain ⟨⟨x,y⟩, hp, he⟩ := Finset.mem_image.mp hb
    let f := criticalSiteTranslate a
    change ({x,y} : Finset (Site L)) = b at he
    rw [←he]
    change ({x,y} : Finset (Site L)).map f.toEmbedding ∈ _
    rw [Finset.map_insert,Finset.map_singleton]
    refine Finset.mem_image.mpr ⟨(f x,f y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    exact (criticalSiteTranslate_adjacent a x y).trans (Finset.mem_filter.mp hp).2

def criticalBondTranslate {L : ℕ} [NeZero L] (a : Site L) :
    SpinSpatialBond L .periodic ≃ SpinSpatialBond L .periodic :=
  Equiv.subtypeEquiv (criticalSiteTranslate a).finsetCongr
    (fun b => (criticalTranslatedBond_iff a b).symm)

theorem criticalBondTranslate_incidence {L : ℕ} [NeZero L] (a : Site L)
    (e : SpinSpatialBond L .periodic) :
    let f := criticalSiteTranslate a
    let g := criticalBondTranslate a
    (f (spinSpatialSrc e) = spinSpatialSrc (g e) ∧ f (spinSpatialDst e) = spinSpatialDst (g e)) ∨
    (f (spinSpatialSrc e) = spinSpatialDst (g e) ∧ f (spinSpatialDst e) = spinSpatialSrc (g e)) := by
  let f := criticalSiteTranslate a
  let g := criticalBondTranslate a
  let x := f (spinSpatialSrc e)
  let y := f (spinSpatialDst e)
  have hPair : ({x,y} : Finset (Site L)) = (g e).val := by
    change _ = e.val.map f.toEmbedding
    conv_rhs => rw [fkSpatialEdgePair_unordered e,Finset.map_insert,Finset.map_singleton]
    rfl
  have hp : ({x,y} : Finset (Site L)) = {spinSpatialSrc (g e),spinSpatialDst (g e)} :=
    hPair.trans (fkSpatialEdgePair_unordered (g e))
  have hx : x = spinSpatialSrc (g e) ∨ x = spinSpatialDst (g e) := by
    have hm : x ∈ ({x,y} : Finset (Site L)) := by simp
    rw [hp] at hm
    simpa using hm
  have hy : y = spinSpatialSrc (g e) ∨ y = spinSpatialDst (g e) := by
    have hm : y ∈ ({x,y} : Finset (Site L)) := by simp
    rw [hp] at hm
    simpa using hm
  have hn : x ≠ y := by
    intro he
    have hc := card_bond (g e).property
    rw [←hPair] at hc
    simp [he] at hc
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact (hn (hx.trans hy.symm)).elim
  · exact Or.inl ⟨hx,hy⟩
  · exact Or.inr ⟨hx,hy⟩
  · exact (hn (hx.trans hy.symm)).elim

theorem criticalMeshFullPair_translate {L : ℕ} [NeZero L] (n : ℕ) (K g : ℝ)
    (x y off : Site L) (s t dt : Fin (n+1)) :
    criticalMeshFullPair L n .periodic K g x y s t =
      criticalMeshFullPair L n .periodic K g (criticalSiteTranslate off x)
        (criticalSiteTranslate off y) (s+dt) (t+dt) := by
  let ev := Equiv.prodCongr (criticalSiteTranslate off) (Equiv.addRight dt)
  let ee : FKTrotterEdge L n .periodic ≃ FKTrotterEdge L n .periodic :=
    Equiv.sumCongr (Equiv.prodCongr (criticalBondTranslate off) (Equiv.addRight dt)) ev
  unfold criticalMeshFullPair
  refine fkFreeConnection_iso ev ee _ _ _ _ _ _ ?_ ?_ (x,s) (y,t)
  · rintro (⟨e,u⟩|⟨z,u⟩) <;> rfl
  · rintro (⟨e,u⟩|⟨z,u⟩)
    · rcases criticalBondTranslate_incidence off e with ⟨hs,hd⟩|⟨hs,hd⟩
      · left
        exact ⟨congrArg (fun w => (w,u+dt)) hs,congrArg (fun w => (w,u+dt)) hd⟩
      · right
        exact ⟨congrArg (fun w => (w,u+dt)) hs,congrArg (fun w => (w,u+dt)) hd⟩
    · left
      refine ⟨rfl,?_⟩
      change (criticalSiteTranslate off z,u+1+dt) = (criticalSiteTranslate off z,u+dt+1)
      congr 1
      ac_rfl

/-- The susceptibility summed over all target vertices and uniformly
over the time circle is independent of the origin in space-time. -/
theorem criticalMeshFullPair_susceptibility {L : ℕ} [NeZero L] (n : ℕ) (K g : ℝ)
    (x z : Site L) (s : Fin (n+1)) :
    ∑ y : Site L, ((n:ℝ)+1)⁻¹ *
      ∑ t : Fin (n+1), criticalMeshFullPair L n .periodic K g z y s t =
      criticalMeshSusceptibility L n .periodic K g x := by
  let a : Site L := (x.1-z.1,x.2-z.2)
  let ev := criticalSiteTranslate a
  let et := Equiv.addRight (-s)
  have hx : ev z = x := by
    apply Prod.ext
    · change z.1 + (x.1-z.1) = x.1
      rw [add_comm,sub_add_cancel]
    · change z.2 + (x.2-z.2) = x.2
      rw [add_comm,sub_add_cancel]
  have hs : s + -s = 0 := add_neg_cancel s
  unfold criticalMeshSusceptibility criticalMeshMean
  apply Fintype.sum_equiv ev
  intro y
  congr 1
  apply Fintype.sum_equiv et
  intro t
  have he := criticalMeshFullPair_translate n K g z y a s t (-s)
  change _ = criticalMeshFullPair L n .periodic K g (ev z) (ev y) (s + -s) (et t) at he
  rw [hx,hs] at he
  exact he

/-- Concrete pointwise finite Simon–Lieb input on the periodic mesh. -/
def criticalPointwiseSimonLieb {r L : ℕ} (n : ℕ) (K g : ℝ)
    (inside : Finset (Site L)) (x : Site L) (outer : CriticalSquareExit r → Site L) : Prop :=
  ∀ y, y ∉ inside → ∀ t : Fin (n+1),
    fkCriticalMeshCorrelation L n .periodic K g x y t ≤
      ∑ p : CriticalSquareExit r × Fin (n+1),
        (Real.tanh (K/((n:ℝ)+1)) *
          fkCriticalMeshCorrelation (2*r+1) n .free K g (criticalBoxCenter r)
            (criticalExitInner r p.1) p.2) *
        criticalMeshFullPair L n .periodic K g (outer p.1) y p.2 t

theorem criticalMesh_simonLieb_of_pointwise {r L : ℕ} [NeZero L] (n : ℕ) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (inside : Finset (Site L))
    (hcard : inside.card = (2*r+1)^2) (x : Site L) (outer : CriticalSquareExit r → Site L)
    (hSL : criticalPointwiseSimonLieb n K g inside x outer) :
    criticalMeshSusceptibility L n .periodic K g x ≤
      ((2*r+1 : ℕ) : ℝ)^2 +
        criticalMeshExitCoeff r n K g * criticalMeshSusceptibility L n .periodic K g x :=
  criticalMesh_simonLieb_recursion n K g hK hg inside hcard x outer hSL
    (fun p => criticalMeshFullPair_susceptibility n K g x (outer p.1) p.2)

/-- From the pointwise finite Simon–Lieb comparison and the susceptibility
divergence input, derive the manuscript's equal-time shell supplier. -/
theorem criticalFreeShell_of_pointwise_simonLieb (K g : ℝ) (hK : 0 < K) (hg : 0 < g)
    (x : ∀ L, Site (L+1))
    (hdiv : Tendsto (fun L => criticalTimeSusceptibility (L+1) .periodic K g (x L)) atTop atTop)
    (hSL : ∀ r : ℕ, 2 ≤ r → ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ (inside : Finset (Site (L+1))) (outer : CriticalSquareExit r → Site (L+1)),
        inside.card = (2*r+1)^2 ∧ criticalPointwiseSimonLieb n K g inside (x L) outer) :
    ∀ r : ℕ, 2 ≤ r → ∃ y : Site (2*r+1), criticalBoxBoundary r y ∧
      (1 / (8*K*Real.exp (2*g))) / ((r:ℝ)+1) ≤
        criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) y := by
  apply criticalFreeShell_of_mesh_recursion K g hK hg x hdiv
  intro r hr
  filter_upwards [hSL r hr] with L hL
  filter_upwards [hL] with n hn
  obtain ⟨inside,outer,hcard,hs⟩ := hn
  exact criticalMesh_simonLieb_of_pointwise n K g hK.le hg inside hcard (x L) outer hs

end TFIMCKG
