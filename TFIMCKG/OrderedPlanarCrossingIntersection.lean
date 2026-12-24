module
public import TFIMCKG.OrderedPlanarCrossingFlux
public import TFIMCKG.OrderedMeasuredBandGraph

/-! Left-right and bottom-top walks in the same unwrapped block chart
must meet. The artificial bottom incoming edge restores flux one on
row zero; it is only an algebraic correction, not part of either walk. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedGridRayPotential {V : Type*} {G : SimpleGraph V} (coord : V→OrderedGridPoint)
    {a b : V} (p : G.Walk a b) (x y : ℕ) : ℤ :=
  orderedGridRayFlux coord x y p + (if y=0 ∧ (coord a).1<x then 1 else 0)

theorem orderedGridRayPotential_horizontal {V : Type*} {G : SimpleGraph V}
    (coord : V→OrderedGridPoint) (hG : ∀ {a b},G.Adj a b→ orderedSquareGridAdjacent (coord a) (coord b))
    {a b : V} (p : G.Walk a b) (ha : (coord a).2=0) (x y : ℕ)
    (hAvoid : ∀ z∈p.support,coord z≠(x,y)) :
    orderedGridRayPotential coord p (x+1) y=orderedGridRayPotential coord p x y := by
  unfold orderedGridRayPotential
  rw [orderedGridRayFlux_horizontal coord hG p x y hAvoid]
  have hno := hAvoid a (by simp)
  have he : (y=0∧(coord a).1<x+1)↔(y=0∧(coord a).1<x) := by
    constructor
    · rintro ⟨h0,hx⟩
      refine ⟨h0,?_⟩
      by_contra hh
      apply hno
      exact Prod.ext (by omega) (by omega)
    · rintro ⟨h0,hx⟩
      exact ⟨h0,by omega⟩
  rw [if_congr he rfl rfl]

theorem orderedGridRayPotential_vertical {V : Type*} {G : SimpleGraph V}
    (coord : V→OrderedGridPoint) (hG : ∀ {a b},G.Adj a b→ orderedSquareGridAdjacent (coord a) (coord b))
    {a b : V} (p : G.Walk a b) (ha : (coord a).2=0) (x y : ℕ)
    (hTop : y<(coord b).2)
    (hAvoid : ∀ z∈p.support,coord z≠(x,y)) :
    orderedGridRayPotential coord p x (y+1)=orderedGridRayPotential coord p x y := by
  have h := orderedGridRayFlux_vertical coord hG p x y hAvoid
  have hb : (coord b).2≠y := by omega
  simp only [orderedGridRowSite,ha,hb,and_false,if_false,sub_zero] at h
  have he : ((coord a).1<x∧0=y)↔(y=0∧(coord a).1<x) := by
    rw [eq_comm (a:=0),and_comm]
  rw [if_congr he rfl rfl] at h
  unfold orderedGridRayPotential
  simp only [Nat.succ_eq_add_one,Nat.add_one_ne_zero,false_and,if_false,add_zero]
  omega

theorem orderedGridRayFlux_left {V : Type*} {G : SimpleGraph V} (coord : V→OrderedGridPoint)
    {a b : V} (p : G.Walk a b) (y : ℕ) :
    orderedGridRayFlux coord 0 y p=0 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [orderedGridRayFlux,orderedGridRayTerm,ih]

theorem orderedGridRayFlux_right {V : Type*} {G : SimpleGraph V} (coord : V→OrderedGridPoint)
    (hG : ∀ {a b},G.Adj a b→ orderedSquareGridAdjacent (coord a) (coord b))
    (W : ℕ) (hW : ∀ z,(coord z).1≤W) {a b : V} (p : G.Walk a b) (y : ℕ) :
    orderedGridRayFlux coord (W+1) y p=
      orderedGridAtLeast y (coord b).2-orderedGridAtLeast y (coord a).2 := by
  induction p with
  | nil => simp [orderedGridRayFlux]
  | @cons a c b e p ih =>
    have hlt : (coord a).1<W+1 := by have := hW a; omega
    have hEdge : orderedGridRayTerm (W+1) y (coord a) (coord c)=
        orderedGridAtLeast y (coord c).2-orderedGridAtLeast y (coord a).2 := by
      rcases hG e with ⟨h,_⟩|⟨h,_⟩
      · simp [orderedGridRayTerm,h]
      · rw [orderedGridRayTerm,if_pos ⟨h,hlt⟩]
    rw [orderedGridRayFlux,hEdge,ih]
    omega

theorem orderedGridRayPotential_const_on_avoiding_walk {V : Type*} {G : SimpleGraph V}
    (coord : V→OrderedGridPoint) (hG : ∀ {a b},G.Adj a b→ orderedSquareGridAdjacent (coord a) (coord b))
    (H : ℕ) (hH : ∀ z,(coord z).2≤H) {a b u v : V}
    (p : G.Walk a b) (ha : (coord a).2=0) (hb : (coord b).2=H)
    (q : G.Walk u v) (hDisj : ∀ z∈q.support,∀ w∈p.support,coord w≠coord z) :
    orderedGridRayPotential coord p (coord u).1 (coord u).2=
      orderedGridRayPotential coord p (coord v).1 (coord v).2 := by
  induction q with
  | nil => rfl
  | @cons x y z e q ih =>
    have hx := hDisj x (by simp)
    have hy := hDisj y (by simp)
    have hT : ∀ t∈q.support,∀ w∈p.support,coord w≠coord t :=
      fun t ht => hDisj t (by simp [ht])
    apply Eq.trans _ (ih hT)
    rcases hG e with ⟨hRow,hX|hX⟩|⟨hCol,hY|hY⟩
    · rw [←hRow,←hX]
      exact (orderedGridRayPotential_horizontal coord hG p ha (coord x).1 (coord x).2 (by simpa using hx)).symm
    · rw [hRow,←hX]
      exact orderedGridRayPotential_horizontal coord hG p ha (coord y).1 (coord y).2 (by simpa using hy)
    · rw [←hCol,←hY]
      exact (orderedGridRayPotential_vertical coord hG p ha (coord x).1 (coord x).2
        (by rw [hb]; have := hH y; omega) (by simpa using hx)).symm
    · rw [hCol,←hY]
      exact orderedGridRayPotential_vertical coord hG p ha (coord y).1 (coord y).2
        (by rw [hb]; have := hH x; omega) (by simpa using hy)

theorem orderedGrid_walks_cross {V : Type*} {G : SimpleGraph V}
    (coord : V→OrderedGridPoint) (hInj : Function.Injective coord)
    (hG : ∀ {a b},G.Adj a b→ orderedSquareGridAdjacent (coord a) (coord b))
    (W H : ℕ) (hW : ∀ z,(coord z).1≤W) (hH : ∀ z,(coord z).2≤H)
    {a b u v : V} (p : G.Walk a b) (q : G.Walk u v)
    (ha : (coord a).2=0) (hb : (coord b).2=H) (hu : (coord u).1=0) (hv : (coord v).1=W) :
    ∃ z,z∈q.support ∧ z∈p.support := by
  by_contra h
  have hDisj : ∀ z∈q.support,∀ w∈p.support,coord w≠coord z := by
    intro z hz w hw he
    exact h ⟨z,hz,by simpa only [hInj he] using hw⟩
  have he := orderedGridRayPotential_const_on_avoiding_walk coord hG H hH p ha hb q hDisj
  have hc : orderedGridRayPotential coord p (W+1) (coord v).2=
      orderedGridRayPotential coord p W (coord v).2 :=
    orderedGridRayPotential_horizontal coord hG p ha W (coord v).2
      (fun z hz he => hDisj v (by simp) z hz (he.trans (Prod.ext hv.symm rfl)))
  have hlo : orderedGridRayPotential coord p 0 (coord u).2=0 := by
    simp [orderedGridRayPotential,orderedGridRayFlux_left]
  have hhi : orderedGridRayPotential coord p (W+1) (coord v).2=1 := by
    have hlt : (coord a).1<W+1 := by have := hW a; omega
    unfold orderedGridRayPotential
    rw [orderedGridRayFlux_right coord hG W hW,ha,hb]
    by_cases h0 : (coord v).2=0
    · simp [h0,orderedGridAtLeast,hlt]
    · simp [h0,orderedGridAtLeast,hH v]
  rw [hu,hv,hlo,←hc,hhi] at he
  omega

theorem orderedPhysicalCrossingPaths_orthogonal_intersect {V : Type*} (G : SimpleGraph V)
    (coord : V→OrderedGridPoint) (hInj : Function.Injective coord)
    (hG : ∀ {a b},G.Adj a b→ orderedSquareGridAdjacent (coord a) (coord b))
    (W H : ℕ) (hW : ∀ z,(coord z).1≤W) (hH : ∀ z,(coord z).2≤H) :
    ∀ P∈orderedPhysicalCrossingPaths G (fun x=>(coord x).1=0) (fun x=>(coord x).1=W),
      ∀ T∈orderedPhysicalCrossingPaths G (fun x=>(coord x).2=0) (fun x=>(coord x).2=H),
        ∃ z,z∈P ∧ z∈T := by
  rintro _ ⟨u,v,hu,hv,q,_,rfl⟩ _ ⟨a,b,ha,hb,p,_,rfl⟩
  exact orderedGrid_walks_cross coord hInj hG W H hW hH p q ha hb hu hv

end TFIMCKG
