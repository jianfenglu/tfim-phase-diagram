module
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
public import Lean.Elab.Tactic.Omega

/-! Signed flux of a finite grid walk across a horizontal half-ray.
Integer telescoping, not continuous topology: when a grid step
avoids the transverse walk, the flux does not change. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

abbrev OrderedGridPoint := ℕ×ℕ

def orderedSquareGridAdjacent (a b : OrderedGridPoint) : Prop :=
  (a.2=b.2∧(a.1+1=b.1∨b.1+1=a.1)) ∨
  (a.1=b.1∧(a.2+1=b.2∨b.2+1=a.2))

theorem orderedSquareGridAdjacent_symm {a b : OrderedGridPoint} :
    orderedSquareGridAdjacent a b → orderedSquareGridAdjacent b a := by
  intro h
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · exact Or.inl ⟨h.symm,h'.symm⟩
  · exact Or.inr ⟨h.symm,h'.symm⟩

def orderedGridAtLeast (y t : ℕ) : ℤ := if y≤t then 1 else 0

def orderedGridRowSite (x y : ℕ) (z : OrderedGridPoint) : ℤ :=
  if z.1<x∧z.2=y then 1 else 0

def orderedGridRayTerm (x y : ℕ) (a b : OrderedGridPoint) : ℤ :=
  if a.1=b.1∧a.1<x then orderedGridAtLeast y b.2-orderedGridAtLeast y a.2 else 0

theorem orderedGridAtLeast_succ_sub (y t : ℕ) :
    orderedGridAtLeast (y+1) t-orderedGridAtLeast y t=-(if t=y then (1:ℤ) else 0) := by
  unfold orderedGridAtLeast
  split_ifs <;> omega

theorem orderedGridRayTerm_horizontal {a b : OrderedGridPoint} (x y : ℕ)
    (h : orderedSquareGridAdjacent a b) (ha : a≠(x,y)) (hb : b≠(x,y)) :
    orderedGridRayTerm (x+1) y a b=orderedGridRayTerm x y a b := by
  rcases a with ⟨u,v⟩
  rcases b with ⟨p,q⟩
  unfold orderedSquareGridAdjacent at h
  have hu (h : u=x) : v≠y := fun e=>ha (Prod.ext h e)
  have hp (h : p=x) : q≠y := fun e=>hb (Prod.ext h e)
  simp only [Prod.fst,Prod.snd] at h
  unfold orderedGridRayTerm orderedGridAtLeast
  simp only [Prod.fst,Prod.snd]
  rcases h with ⟨hr,_⟩|⟨hc,hv⟩
  · simp [hr]
  · change u=p at hc
    subst p
    rcases hv with hv|hv <;> split_ifs <;> omega

theorem orderedGridRayTerm_vertical {a b : OrderedGridPoint} (x y : ℕ)
    (h : orderedSquareGridAdjacent a b) (ha : a≠(x,y)) (hb : b≠(x,y)) :
    orderedGridRayTerm x (y+1) a b-orderedGridRayTerm x y a b =
      orderedGridRowSite x y a-orderedGridRowSite x y b := by
  rcases a with ⟨u,v⟩
  rcases b with ⟨p,q⟩
  unfold orderedSquareGridAdjacent at h
  have hu (h : u=x) : v≠y := fun e=>ha (Prod.ext h e)
  have hp (h : p=x) : q≠y := fun e=>hb (Prod.ext h e)
  simp only [Prod.fst,Prod.snd] at h
  rcases h with ⟨hr,hs⟩|⟨hc,_⟩
  · change v=q at hr
    subst q
    unfold orderedGridRayTerm orderedGridRowSite
    simp only [Prod.fst,Prod.snd]
    rcases hs with hs|hs <;> split_ifs <;> omega
  · change u=p at hc
    subst p
    by_cases hx : u<x
    · simp only [orderedGridRayTerm,orderedGridRowSite,Prod.fst,Prod.snd,true_and,hx,if_true]
      have h₁ := orderedGridAtLeast_succ_sub y v
      have h₂ := orderedGridAtLeast_succ_sub y q
      omega
    · simp [orderedGridRayTerm,orderedGridRowSite,hx]

def orderedGridRayFlux {V : Type*} {G : SimpleGraph V} (coord : V→OrderedGridPoint)
    (x y : ℕ) {a b : V} : G.Walk a b → ℤ
  | .nil => 0
  | .cons (u:=p) (v:=q) _ tail =>
      orderedGridRayTerm x y (coord p) (coord q)+orderedGridRayFlux coord x y tail

theorem orderedGridRayFlux_horizontal {V : Type*} {G : SimpleGraph V}
    (coord : V→OrderedGridPoint) (hG : ∀ {a b},G.Adj a b→ orderedSquareGridAdjacent (coord a) (coord b))
    {a b : V} (p : G.Walk a b) (x y : ℕ) (hAvoid : ∀ z∈p.support,coord z≠(x,y)) :
    orderedGridRayFlux coord (x+1) y p=orderedGridRayFlux coord x y p := by
  induction p with
  | nil => rfl
  | @cons a c b e p ih =>
    have ha := hAvoid a (by simp)
    have hc := hAvoid c (by simp)
    have hs : ∀ z∈p.support,coord z≠(x,y) := fun z hz => hAvoid z (by simp [hz])
    rw [orderedGridRayFlux,orderedGridRayFlux,orderedGridRayTerm_horizontal x y (hG e) ha hc,ih hs]

theorem orderedGridRayFlux_vertical {V : Type*} {G : SimpleGraph V}
    (coord : V→OrderedGridPoint) (hG : ∀ {a b},G.Adj a b→ orderedSquareGridAdjacent (coord a) (coord b))
    {a b : V} (p : G.Walk a b) (x y : ℕ) (hAvoid : ∀ z∈p.support,coord z≠(x,y)) :
    orderedGridRayFlux coord x (y+1) p-orderedGridRayFlux coord x y p =
      orderedGridRowSite x y (coord a)-orderedGridRowSite x y (coord b) := by
  induction p with
  | nil => simp [orderedGridRayFlux]
  | @cons a c b e p ih =>
    have ha := hAvoid a (by simp)
    have hc := hAvoid c (by simp)
    have hs : ∀ z∈p.support,coord z≠(x,y) := fun z hz => hAvoid z (by simp [hz])
    have h₁ := orderedGridRayTerm_vertical x y (hG e) ha hc
    have h₂ := ih hs
    simp only [orderedGridRayFlux]
    omega

end TFIMCKG
