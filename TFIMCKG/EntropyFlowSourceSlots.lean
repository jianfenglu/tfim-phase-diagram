module
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

/-! Each physical source remains a separate label. A finite embedding
colors at most m sources at each site with m slots, without padding the
answer with an additional factor of volume. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators

theorem entropyFlow_exists_sourceSlots {q S : Type*} [Fintype q] [Fintype S]
    [DecidableEq S] (i : q→S) (m : ℕ)
    (hm : ∀y,(Finset.univ.filter (fun x : q=>i x=y)).card≤m) :
    ∃ e : q ↪ (S×Fin m), ∀ x,(e x).1=i x := by
  classical
  let B (y : S) := Finset.univ.filter (fun x : q=>i x=y)
  let code (y : S) (a : B y) : Fin m :=
    Fin.castLE (hm y) ((B y).equivFin a)
  have hcode (y : S) : Function.Injective (code y) :=
    (Fin.castLE_injective (hm y)).comp (B y).equivFin.injective
  have hCodeEq (u v : S) (h : u=v) (x : B u) (y : B v) (hxy : x.val=y.val) :
      code u x=code v y := by
    subst v
    exact congrArg (code u) (Subtype.ext hxy)
  let F (x : q) : B (i x) := ⟨x,by simp [B]⟩
  let e (x : q) : S×Fin m := (i x,code (i x) (F x))
  have hi : Function.Injective e := by
    intro x y h
    have hp : i x=i y := congrArg Prod.fst h
    let x' : B (i y) := ⟨x,by simp [B,hp]⟩
    have hxe : code (i x) (F x)=code (i y) x' := hCodeEq _ _ hp _ _ rfl
    have hse : code (i y) x'=code (i y) (F y) := hxe.symm.trans (congrArg Prod.snd h)
    exact congrArg Subtype.val (hcode _ hse)
  exact ⟨⟨e,hi⟩,fun _=>rfl⟩

def entropyFlowSourceAt {q P : Type*} (e : q ↪ P) (p : P) (f : q→ℝ) : ℝ := by
  classical
  exact if h : ∃x,e x=p then f h.choose else 0

/-- Finite sums over physical labels equal slot sums with exact zero for
vacant slots. The equivalence needs no default source and allows empty q. -/
theorem entropyFlow_slots_sum {q P : Type*} [Fintype q] [Fintype P]
    (e : q ↪ P) (f : q→ℝ) : ∑ x,f x=∑p,entropyFlowSourceAt e p f := by
  classical
  rw [←Finset.sum_fiberwise Finset.univ (fun x=>e x) f]
  apply Finset.sum_congr rfl
  intro p _
  unfold entropyFlowSourceAt
  by_cases h : ∃ x,e x=p
  · rw [dite_eq_left h]
    have hF : Finset.univ.filter (fun x : q=>e x=p)={h.choose} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun hx=>e.injective (hx.trans h.choose_spec.symm),fun hx=>hx ▸ h.choose_spec⟩
    rw [hF,Finset.sum_singleton]
  · rw [dite_eq_right h]
    have hF : Finset.univ.filter (fun x : q=>e x=p)=∅ := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      exact fun hx=>h ⟨x,hx⟩
    rw [hF,Finset.sum_empty]

end TFIMCKG
