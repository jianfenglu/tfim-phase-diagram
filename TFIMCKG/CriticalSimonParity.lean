module
public import TFIMCKG.OrderedEdwardsSokal
public import Mathlib.Data.ZMod.Basic
/-! Mod-two source and reachability facts for a finite multigraph.
No simplicity or orientation condition is imposed on the edge labels. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

abbrev SimonBit := ZMod 2

def simonDelta {V : Type*} (x v : V) : SimonBit := if x = v then 1 else 0

def simonPair {V : Type*} (x y : V) : V → SimonBit := simonDelta x + simonDelta y

def simonFlow {V E : Type*} [Fintype E] (s d : E → V) (f : E → SimonBit) : V → SimonBit :=
  fun v => ∑ e, f e * simonPair (s e) (d e) v

theorem simonBit_add_self (x : SimonBit) : x + x = 0 := by
  calc
    x+x = (2:SimonBit)*x := (two_mul x).symm
    _ = 0 := by rw [show (2:SimonBit) = 0 by decide, zero_mul]

theorem simonBit_eq_zero_or_one (x : SimonBit) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem simonFlow_add {V E : Type*} [Fintype E] (s d : E → V) (f q : E → SimonBit) :
    simonFlow s d (f + q) = simonFlow s d f + simonFlow s d q := by
  funext v
  simp [simonFlow, add_mul, Finset.sum_add_distrib]

theorem simonFlow_zero {V E : Type*} [Fintype E] (s d : E → V) :
    simonFlow s d 0 = 0 := by
  funext v
  simp [simonFlow]

theorem simonFlow_delta {V E : Type*} [Fintype E] (s d : E → V) (e : E) :
    simonFlow s d (simonDelta e) = simonPair (s e) (d e) := by
  funext v
  simp [simonFlow, simonDelta, ite_mul]

def simonInsideFlag {V E : Type*} (s d : E → V) (A : Set V) (f : E → SimonBit) (e : E) : Bool :=
  decide (s e ∈ A ∧ d e ∈ A ∧ f e = 1)

theorem simonConnected_interior_flow {V E : Type*} [Fintype E] (s d : E → V)
    (A : Set V) (f : E → SimonBit) {x y : V}
    (h : fkIntrinsicConnected s d (simonInsideFlag s d A f) x y) :
    ∃ p : E → SimonBit, simonFlow s d p = simonPair x y ∧
      ∀ e, p e = 0 ∨ (s e ∈ A ∧ d e ∈ A ∧ f e = 1) := by
  induction h with
  | rel u v huv =>
    obtain ⟨e, he, rfl, rfl⟩ := huv
    exact ⟨simonDelta e, simonFlow_delta s d e, fun h => by
      by_cases hh : e=h
      · subst h
        exact Or.inr (of_decide_eq_true he)
      · exact Or.inl (ite_eq_right hh)⟩
  | refl u =>
    refine ⟨0, ?_, fun _ => Or.inl rfl⟩
    rw [simonFlow_zero]
    funext v
    exact (simonBit_add_self (simonDelta u v)).symm
  | symm u v huv hi =>
    obtain ⟨p,hp,hs⟩ := hi
    exact ⟨p,hp.trans (add_comm _ _),hs⟩
  | trans u v w huv hvw ih₁ ih₂ =>
    obtain ⟨p,hp,hs⟩ := ih₁
    obtain ⟨q,hq,ht⟩ := ih₂
    refine ⟨p+q, ?_, ?_⟩
    · rw [simonFlow_add,hp,hq]
      funext z
      change (simonDelta u z + simonDelta v z) + (simonDelta v z + simonDelta w z) = _
      rw [add_assoc, ← add_assoc (simonDelta v z), simonBit_add_self, zero_add]
      rfl
    · intro e
      rcases hs e with h₁|h₁
      · rcases ht e with h₂|h₂
        · exact Or.inl (by change p e + q e = 0; simp [h₁,h₂])
        · exact Or.inr h₂
      · exact Or.inr h₁

private theorem simon_sum_delta {V : Type*} [Fintype V] (A : Finset V) (x : V) :
    (∑ v ∈ A, simonDelta x v) = if x ∈ A then 1 else 0 := by
  by_cases hx : x∈A
  · rw [ite_eq_left hx, Finset.sum_eq_single x]
    · simp [simonDelta]
    · intro v _ hv
      simp [simonDelta,hv.symm]
    · simp [hx]
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro v hv
    have hn : x ≠ v := by rintro rfl; exact hx hv
    simp [simonDelta,hn]

theorem simonInteriorCut_exists {V E : Type*} [Fintype V] [Fintype E]
    (s d : E → V) (A : Set V) (f : E → SimonBit) (x y : V) (hx : x∈A) (hy : y∉A)
    (hf : simonFlow s d f = simonPair x y) :
    ∃ (e : E) (a b : V), f e = 1 ∧ a ∈ A ∧ b ∉ A ∧
      ((s e=a ∧ d e=b) ∨ (s e=b ∧ d e=a)) ∧
      fkIntrinsicConnected s d (simonInsideFlag s d A f) x a := by
  let C : Finset V := Finset.univ.filter (fkIntrinsicConnected s d (simonInsideFlag s d A f) x)
  have hmem (z : V) : z ∈ C ↔ fkIntrinsicConnected s d (simonInsideFlag s d A f) x z := by
    simp [C]
  have hCA (z : V) (hz : z∈C) : z∈A := by
    have hcol := fkIntrinsicConnected_color_eq (src:=s) (dst:=d)
      (ω:=simonInsideFlag s d A f) (s:=fun v=>decide (v∈A)) (by
        intro e he
        obtain ⟨hs,hd,_⟩ := of_decide_eq_true he
        simp [hs,hd])
      ((hmem z).mp hz)
    change decide (x∈A) = decide (z∈A) at hcol
    exact of_decide_eq_true (hcol.symm.trans (decide_eq_true hx))
  have hxc : x ∈ C := (hmem x).mpr (Relation.EqvGen.refl _)
  have hyc : y ∉ C := fun h => hy (hCA y h)
  by_contra! hn
  have hsupp (e : E) (he : f e = 1) : s e∈C ↔ d e∈C := by
    constructor
    · intro hs
      have hsA := hCA (s e) hs
      have hcon := (hmem _).mp hs
      have hdA : d e∈A := by
        by_contra hno
        exact hn e (s e) (d e) he hsA hno (Or.inl ⟨rfl,rfl⟩) hcon
      exact (hmem _).mpr (Relation.EqvGen.trans _ _ _ hcon
        (Relation.EqvGen.rel _ _ ⟨e, decide_eq_true ⟨hsA,hdA,he⟩,rfl,rfl⟩))
    · intro hd
      have hdA := hCA (d e) hd
      have hcon := (hmem _).mp hd
      have hsA : s e∈A := by
        by_contra hno
        exact hn e (d e) (s e) he hdA hno (Or.inr ⟨rfl,rfl⟩) hcon
      exact (hmem _).mpr (Relation.EqvGen.trans _ _ _ hcon
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
          ⟨e, decide_eq_true ⟨hsA,hdA,he⟩,rfl,rfl⟩)))
  have hzero : (∑ v ∈ C, simonFlow s d f v) = 0 := by
    unfold simonFlow
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    rw [← Finset.mul_sum]
    unfold simonPair
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, simon_sum_delta, simon_sum_delta]
    rcases simonBit_eq_zero_or_one (f e) with he|he
    · simp [he]
    · rcases em (s e∈C) with hs|hs
      · have hd := (hsupp e he).mp hs
        simp [he,hs,hd,simonBit_add_self]
      · have hd : d e∉C := fun h => hs ((hsupp e he).mpr h)
        simp [hs,hd]
  rw [hf] at hzero
  simp only [simonPair, Pi.add_apply, Finset.sum_add_distrib, simon_sum_delta, hxc, hyc,
    ite_true, ite_false, add_zero] at hzero
  exact one_ne_zero hzero

end TFIMCKG
