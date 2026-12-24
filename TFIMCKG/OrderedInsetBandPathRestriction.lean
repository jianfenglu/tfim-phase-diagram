module
public import TFIMCKG.OrderedInsetSquareGeometry
public import TFIMCKG.OrderedBornCountedWaveBand

/-! Inset band crossings come from the actual measured square graph,
with edges restricted to vertices in the stated physical band. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedBandInducedGraph {V : Type*} (G : SimpleGraph V) (B : V→Prop) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ B x ∧ B y
  symm := ⟨fun _ _ h=>⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h=>G.loopless.irrefl _ h.1⟩

theorem orderedBandInducedGraph_le {V : Type*} (G : SimpleGraph V) (B : V→Prop) :
    orderedBandInducedGraph G B≤G := fun _ _ h=>h.1

theorem orderedBandInducedWalk_support {V : Type*} (G : SimpleGraph V) (B : V→Prop)
    {x y : V} (p : (orderedBandInducedGraph G B).Walk x y) (hx : B x) :
    ∀ z∈p.support,B z := by
  induction p with
  | @nil u =>
    intro z hz
    have he : z=u := by simpa using hz
    exact he.symm ▸ hx
  | @cons x y q h p ih =>
    intro z hz
    simp only [SimpleGraph.Walk.support_cons,List.mem_cons] at hz
    exact hz.elim (fun he=>he.symm ▸ hx) (fun ht=>ih h.2.2 z ht)

theorem orderedBandInduced_crossing_in_full {V : Type*} (G : SimpleGraph V) (B left right : V→Prop) :
    orderedPhysicalCrossingPaths (orderedBandInducedGraph G B) (fun x=>left x∧B x) (fun x=>right x∧B x) ⊆
      {P | P∈orderedPhysicalCrossingPaths G left right∧∀ z∈P,B z} := by
  rintro P ⟨x,y,hx,hy,p,hp,rfl⟩
  let p' := p.mapLe (orderedBandInducedGraph_le G B)
  refine ⟨⟨x,y,hx.1,hy.1,p',hp.mapLe _,?_⟩,?_⟩
  · ext z
    simp only [Set.mem_setOf_eq,p',SimpleGraph.Walk.support_mapLe_eq_support]
  · exact orderedBandInducedWalk_support G B p hx.2

def orderedInsetBandPred {q : ℕ} (axis : Bool) (lo hi : ℕ) (j : Bool) (x : OrderedMeasuredBoard q) : Prop :=
  if j then hi≤(orderedPhysicalAxis axis x).val else (orderedPhysicalAxis axis x).val<lo

theorem orderedInset_horizontal_crossing_in_band (q lo hi : ℕ) (j : Bool) :
    orderedPhysicalCrossingPaths
      (orderedBandInducedGraph (tfimCutGraph q .free) (orderedInsetBandPred false lo hi j))
      (fun x=>x.1.val=0∧orderedInsetBandPred false lo hi j x)
      (fun x=>x.1.val=q-1∧orderedInsetBandPred false lo hi j x)⊆
      orderedInsetHorizontalBand q lo hi j :=
  orderedBandInduced_crossing_in_full (tfimCutGraph q .free) (orderedInsetBandPred false lo hi j)
    (fun x=>x.1.val=0) (fun x=>x.1.val=q-1)

theorem orderedInset_vertical_crossing_in_band (q lo hi : ℕ) (j : Bool) :
    orderedPhysicalCrossingPaths
      (orderedBandInducedGraph (tfimCutGraph q .free) (orderedInsetBandPred true lo hi j))
      (fun x=>x.2.val=0∧orderedInsetBandPred true lo hi j x)
      (fun x=>x.2.val=q-1∧orderedInsetBandPred true lo hi j x)⊆
      orderedInsetVerticalBand q lo hi j :=
  orderedBandInduced_crossing_in_full (tfimCutGraph q .free) (orderedInsetBandPred true lo hi j)
    (fun x=>x.2.val=0) (fun x=>x.2.val=q-1)

end TFIMCKG
