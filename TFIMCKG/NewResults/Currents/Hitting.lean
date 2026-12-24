module

public import TFIMCKG.NewResults.Currents.Visits

/-!
# Choosing the two families to join

Appendix I.2.2, L4556–4568. Take the *largest* of the three hitting
numbers for the trial budget. Only the other two families need to be
hit. This avoids an ordering convention for ties and empty families.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {R I : Type} {M : ℕ} (f : GraphFKVertex R M → I)

def HitsParts (A : I → Prop) (T : Finset R) : Prop :=
  ∀ i, A i → ∃ x, f x = i ∧ x.1 ∈ T

def HasAvoider (A : I → Prop) (b : ℕ) : Prop :=
  ∀ U : Finset R, U.card < b → ∃ i, A i ∧ ∀ x, f x = i → x.1 ∉ U

theorem exists_min_hitsParts [Fintype R] (hf : Function.Surjective f) (A : I → Prop) :
    ∃ T, HitsParts f A T ∧ HasAvoider f A T.card := by
  let H := Finset.univ.filter (HitsParts f A)
  have hmem (S : Finset R) : S ∈ H ↔ HitsParts f A S := by simp [H]
  have h : (Finset.univ : Finset R) ∈ H := by
    refine (hmem _).mpr fun i _ => ?_
    obtain ⟨x,hx⟩ := hf i
    exact ⟨x,hx,Finset.mem_univ _⟩
  obtain ⟨T,hT,hmin⟩ := H.exists_min_image Finset.card ⟨_,h⟩
  refine ⟨T,(hmem T).mp hT,fun U hu => ?_⟩
  by_contra! h
  exact hu.not_ge (hmin U ((hmem U).mpr h))

/-- Every set of fewer than b rods misses a part whose charge pairs
nontrivially with each marked part. -/
def ChargeSelection (p q : I → ZMod 2) (A : I → Prop) : Prop :=
  ∃ (T : Finset R) (b : ℕ), HitsParts f A T ∧ T.card ≤ 2*b ∧
    HasAvoider f (fun i => ∀ j, A j → p j * q i + q j * p i ≠ 0) b

variable {f} {p q : I → ZMod 2}

private theorem select_two [DecidableEq R] {A B C F : I → Prop} {T U : Finset R}
    {b : ℕ} (hT : HitsParts f A T) (hU : HitsParts f B U) (hc : HasAvoider f C b)
    (ht : T.card ≤ b) (hu : U.card ≤ b)
    (hf : ∀ i, F i → A i ∨ B i)
    (hp : ∀ i, C i → ∀ j, F j → p j * q i + q j * p i ≠ 0) :
    ChargeSelection f p q F := by
  refine ⟨T ∪ U,b,?_,(Finset.card_union_le _ _).trans (by omega),?_⟩
  · intro i hi
    rcases hf i hi with h|h
    · obtain ⟨x,hx,he⟩ := hT i h
      exact ⟨x,hx,Finset.mem_union_left _ he⟩
    · obtain ⟨x,hx,he⟩ := hU i h
      exact ⟨x,hx,Finset.mem_union_right _ he⟩
  · intro S hs
    obtain ⟨i,hi,he⟩ := hc S hs
    exact ⟨i,hp i hi,he⟩

theorem exists_chargeSelection [Fintype R] [DecidableEq R] (hf : Function.Surjective f)
    (p q : I → ZMod 2) :
    ChargeSelection f p q (fun i => p i ≠ 0) ∨
    ChargeSelection f p q (fun i => q i ≠ 0) ∨
    ChargeSelection f p q (fun i => p i + q i ≠ 0) := by
  obtain ⟨A,ha,ha'⟩ := exists_min_hitsParts f hf (fun i => p i ≠ 0 ∧ q i = 0)
  obtain ⟨B,hb,hb'⟩ := exists_min_hitsParts f hf (fun i => p i = 0 ∧ q i ≠ 0)
  obtain ⟨C,hc,hc'⟩ := exists_min_hitsParts f hf (fun i => p i ≠ 0 ∧ q i ≠ 0)
  by_cases hu : A.card ≤ B.card ∧ C.card ≤ B.card
  · left
    refine select_two ha hc hb' hu.1 hu.2 (fun i hi => ?_) ?_
    · by_cases h : q i = 0
      · exact Or.inl ⟨hi,h⟩
      · exact Or.inr ⟨hi,h⟩
    · intro i hi j hj
      rw [hi.1,mul_zero,add_zero]
      exact mul_ne_zero hj hi.2
  by_cases hv : B.card ≤ A.card ∧ C.card ≤ A.card
  · right; left
    refine select_two hb hc ha' hv.1 hv.2 (fun i hi => ?_) ?_
    · by_cases h : p i = 0
      · exact Or.inl ⟨h,hi⟩
      · exact Or.inr ⟨h,hi⟩
    · intro i hi j hj
      rw [hi.2,mul_zero,zero_add]
      exact mul_ne_zero hj hi.1
  right; right
  refine select_two ha hb hc' (by omega) (by omega) (fun i hi => ?_) ?_
  · have h : ∀ u v : ZMod 2, u + v ≠ 0 → (u ≠ 0 ∧ v = 0) ∨ (u = 0 ∧ v ≠ 0) := by decide
    exact h _ _ hi
  · intro i hi j hj
    have h : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
    rwa [h _ hi.1,h _ hi.2,mul_one,mul_one]

end TFIMCKG
