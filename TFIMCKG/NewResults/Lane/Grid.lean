module

public import TFIMCKG.NewResults.Glue.Road
public import TFIMCKG.OrderedPlanarCrossingIntersection

/-!
# Meeting of projected crossings

Appendix J.8.4, pp. 137–138, L5343. A step may collapse under projection.
The two paths have a common grid point, with a witness in each region.
-/

public section
namespace TFIMCKG.Glue
open scoped Classical

/-- Project a masked path and keep a preimage in the region for each visited point. -/
private theorem Via.project_walk {V E T : Type} {s d : E → V} {U : E → Bool} {C : Set V}
    {a b : V} (hp : Via s d U C a b) (G : SimpleGraph T)
    (F : ∀ x ∈ C, T)
    (hstep : ∀ e (hs : s e ∈ C) (hd : d e ∈ C),
      F (s e) hs = F (d e) hd ∨ G.Adj (F (s e) hs) (F (d e) hd)) :
    ∃ p : G.Walk (F a hp.left) (F b hp.right),
      ∀ z ∈ p.support, ∃ x, ∃ hx : x ∈ C, F x hx = z := by
  let edge (x y : V) := ∃ e, orderedAnnulusRegionMask s d C U e = true ∧ s e = x ∧ d e = y
  have path : Relation.ReflTransGen (Relation.SymmGen edge) a b := by
    rw [Relation.EqvGen.reflTransGen_symmGen]
    exact hp.path
  have step (x y : V) (hxy : edge x y) :
      ∃ hx : x ∈ C, ∃ hy : y ∈ C, F x hx = F y hy ∨ G.Adj (F x hx) (F y hy) := by
    obtain ⟨e,he,rfl,rfl⟩ := hxy
    obtain ⟨hs,hd⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp he).2
    exact ⟨hs,hd,hstep e hs hd⟩
  have aux {w : V} (hw : Relation.ReflTransGen (Relation.SymmGen edge) a w) :
      ∃ hm : w ∈ C, ∃ p : G.Walk (F a hp.left) (F w hm),
        ∀ z ∈ p.support, ∃ x, ∃ hx : x ∈ C, F x hx = z := by
    induction hw with
    | refl =>
      refine ⟨hp.left,.nil,?_⟩
      intro z hz
      exact ⟨a,hp.left,(SimpleGraph.Walk.mem_support_nil_iff.mp hz).symm⟩
    | @tail x y _ he ih =>
      obtain ⟨hx,p,hp'⟩ := ih
      have hs : ∃ hy : y ∈ C, F x hx = F y hy ∨ G.Adj (F x hx) (F y hy) := by
        rcases he with he|he
        · obtain ⟨_,hy,had⟩ := step x y he
          exact ⟨hy,had⟩
        obtain ⟨hy,_,had⟩ := step y x he
        exact ⟨hy,had.imp Eq.symm (fun h => h.symm)⟩
      obtain ⟨hy,he|he⟩ := hs
      · refine ⟨hy,?_⟩
        rw [← he]
        exact ⟨p,hp'⟩
      refine ⟨hy,p.concat he,?_⟩
      intro z hz
      rw [SimpleGraph.Walk.support_concat,List.mem_append,List.mem_singleton] at hz
      exact hz.elim (hp' z) (fun h => ⟨y,hy,h.symm⟩)
  obtain ⟨_,p,hp'⟩ := aux path
  exact ⟨p,hp'⟩

/-- Horizontal and vertical crossings meet after projection to a common rectangle.
The coordinates need not distinguish the original vertices. -/
theorem Via.grid_meet {V E : Type} {s d : E → V} {U W : E → Bool} {C Q : Set V}
    {a b u v : V} (hp : Via s d U C a b) (hq : Via s d W Q u v)
    (X Y : V → ℕ) (l r f t : ℕ)
    (hbox : ∀ w ∈ C ∪ Q, l ≤ X w ∧ X w ≤ r ∧ f ≤ Y w ∧ Y w ≤ t)
    (hgrid : ∀ e, s e ∈ C ∪ Q → d e ∈ C ∪ Q →
      (X (s e), Y (s e)) = (X (d e), Y (d e)) ∨
      orderedSquareGridAdjacent (X (s e), Y (s e)) (X (d e), Y (d e)))
    (ha : X a = l) (hb : X b = r) (hu : Y u = f) (hv : Y v = t) :
    ∃ p ∈ C, ∃ q ∈ Q, X p = X q ∧ Y p = Y q := by
  let T := {p : OrderedGridPoint // l ≤ p.1 ∧ p.1 ≤ r ∧ f ≤ p.2 ∧ p.2 ≤ t}
  let G : SimpleGraph T := {
    Adj := fun x y => orderedSquareGridAdjacent x.val y.val
    symm := ⟨fun _ _ h => orderedSquareGridAdjacent_symm h⟩
    loopless := ⟨by
      intro x h
      unfold orderedSquareGridAdjacent at h
      omega⟩ }
  let F (x : V) (hx : x ∈ C ∪ Q) : T := ⟨(X x,Y x),hbox x hx⟩
  have hs (e : E) (h : s e ∈ C ∪ Q) (h' : d e ∈ C ∪ Q) :
      F (s e) h = F (d e) h' ∨ G.Adj (F (s e) h) (F (d e) h') :=
    (hgrid e h h').imp (fun he => Subtype.ext he) (fun he => he)
  obtain ⟨p,hpc⟩ := hp.project_walk G (fun x h => F x (Or.inl h))
    (fun e hs' hd' => hs e (Or.inl hs') (Or.inl hd'))
  obtain ⟨q,hqc⟩ := hq.project_walk G (fun x h => F x (Or.inr h))
    (fun e hs' hd' => hs e (Or.inr hs') (Or.inr hd'))
  let coord (x : T) : OrderedGridPoint := (x.val.1 - l,x.val.2 - f)
  have hi : Function.Injective coord := by
    intro x y h
    have hx := x.property
    have hy := y.property
    change (x.val.1 - l,x.val.2 - f) = (y.val.1 - l,y.val.2 - f) at h
    rw [Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  have hg : ∀ {x y}, G.Adj x y → orderedSquareGridAdjacent (coord x) (coord y) := by
    intro x y h
    have hx := x.property
    have hy := y.property
    change orderedSquareGridAdjacent x.val y.val at h
    simp only [orderedSquareGridAdjacent,coord] at h ⊢
    omega
  obtain ⟨z,hzp,hzq⟩ := orderedGrid_walks_cross coord hi hg (r - l) (t - f)
    (fun x => Nat.sub_le_sub_right x.property.2.1 l)
    (fun x => Nat.sub_le_sub_right x.property.2.2.2 f) q p
    (by change Y u - f = 0; rw [hu,Nat.sub_self]) (by change Y v - f = t - f; rw [hv])
    (by change X a - l = 0; rw [ha,Nat.sub_self]) (by change X b - l = r - l; rw [hb])
  obtain ⟨x,hx,hex⟩ := hpc z hzp
  obtain ⟨y,hy,hey⟩ := hqc z hzq
  have hxy : (X x,Y x) = (X y,Y y) := congrArg (fun c : T => c.val) (hex.trans hey.symm)
  exact ⟨x,hx,y,hy,Prod.mk.inj hxy⟩

end TFIMCKG.Glue
