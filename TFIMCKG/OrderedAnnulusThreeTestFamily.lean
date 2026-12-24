module
public import TFIMCKG.OrderedAnnulusTestForest
public import TFIMCKG.OrderedAnnulusMeasuredTestIndices
public import TFIMCKG.OrderedAnnulusAttachmentLarge

/-! One branch per actual active class: regular parent, short
death, or attachment to a possibly configuration-dependent
realized full-clock regular parent. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {L E : Type*}

def orderedAnnulusBranchDeath (reg : Finset L) (vol : L → ℝ) (x : L) : Prop :=
  x ∉ reg ∧ vol x < 1

def orderedAnnulusThreeSet (reg : Finset L) (vol : L → ℝ)
    (A D H : L → Finset E) (x : L) : Finset E :=
  if x∈reg then A x else if vol x<1 then D x else H x

def orderedAnnulusThreeEvent (reg : Finset L) (vol : L → ℝ)
    (A D H : L → (E → Bool) → Prop) (x : L) (a : E → Bool) : Prop :=
  if x∈reg then A x a else if vol x<1 then D x a else H x a

theorem orderedAnnulusThreeSet_has_rate {V : Type*} [Fintype V] [Fintype E]
    (s d : E → V) (J : E → ℝ) (reg : Finset L) (vol : L → ℝ)
    (A D H : L → Finset E) (P Q R : L → (E → Bool) → Prop)
    (p : ℝ) (x : L)
    (hA : x∈reg → orderedFKUniformTrial s d J (A x) (P x) p)
    (hD : x∉reg → vol x<1 → orderedFKUniformTrial s d J (D x) (Q x) p)
    (hH : x∉reg → 1≤vol x → orderedFKUniformTrial s d J (H x) (R x) p) :
    orderedFKUniformTrial s d J (orderedAnnulusThreeSet reg vol A D H x)
      (orderedAnnulusThreeEvent reg vol P Q R x) p := by
  by_cases hR : x∈reg
  · have h : orderedAnnulusThreeEvent reg vol P Q R x = P x := by
      funext a; simp [orderedAnnulusThreeEvent,hR]
    rw [h,show orderedAnnulusThreeSet reg vol A D H x=A x by simp [orderedAnnulusThreeSet,hR]]
    exact hA hR
  · by_cases hS : vol x<1
    · have h : orderedAnnulusThreeEvent reg vol P Q R x = Q x := by
        funext a; simp [orderedAnnulusThreeEvent,hR,hS]
      rw [h,show orderedAnnulusThreeSet reg vol A D H x=D x by simp [orderedAnnulusThreeSet,hR,hS]]
      exact hD hR hS
    · have h : orderedAnnulusThreeEvent reg vol P Q R x = R x := by
        funext a; simp [orderedAnnulusThreeEvent,hR,hS]
      rw [h,show orderedAnnulusThreeSet reg vol A D H x=H x by simp [orderedAnnulusThreeSet,hR,hS]]
      exact hH hR (le_of_not_gt hS)

def orderedAnnulusWholeRank (len : ℕ) (label : ℕ → L) (x : L) : ℕ :=
  if x∈orderedAnnulusRegularLabels len label then orderedAnnulusLabelRank len label x else len

theorem orderedAnnulusWholeRank_attaches (len : ℕ) (label : ℕ → L) (x y : L)
    (hx : x∉orderedAnnulusRegularLabels len label) (hy : y∈orderedAnnulusRegularLabels len label) :
    orderedAnnulusWholeRank len label y < orderedAnnulusWholeRank len label x := by
  simp only [orderedAnnulusWholeRank,ite_eq_left hy,ite_eq_right hx]
  exact (orderedAnnulusLabelRank_mem len label y hy).1

theorem orderedAnnulusWholeRank_regular (len : ℕ) (label : ℕ → L) (x : L)
    (hx : x∈orderedAnnulusRegularLabels len label) (hr : x≠label 0) :
    let y := orderedAnnulusRegularParent len label x
    y∈orderedAnnulusRegularLabels len label ∧
      orderedAnnulusWholeRank len label y<orderedAnnulusWholeRank len label x := by
  obtain ⟨_,_,_,_,hy,h⟩ := orderedAnnulusRegularParent_rank len label x hx hr
  refine ⟨hy,?_⟩
  simpa only [orderedAnnulusWholeRank,ite_eq_left hy,ite_eq_left hx] using h

/-- A nonregular successful child chooses *the realized* parent.
No deterministic attachment parent is assumed before the test. -/
theorem orderedAnnulus_parents_of_three_types {L : Type*}
    (len : ℕ) (label : ℕ → L) (T : Finset L) (hRoot : label 0∉T)
    (A H : L → Prop) (Connect : L → L → Prop)
    (hA : ∀ x∈T, x∈orderedAnnulusRegularLabels len label → A x →
      Connect x (orderedAnnulusRegularParent len label x))
    (hH : ∀ x∈T, x∉orderedAnnulusRegularLabels len label → H x →
      ∃ y∈orderedAnnulusRegularLabels len label, Connect x y) :
    ∃ parent : L → L, ∀ x∈T,
      (if x∈orderedAnnulusRegularLabels len label then A x else H x) →
      parent x ∈ orderedAnnulusRegularLabels len label ∧
      orderedAnnulusWholeRank len label (parent x) < orderedAnnulusWholeRank len label x ∧
      Connect x (parent x) := by
  let Reg := orderedAnnulusRegularLabels len label
  let parent (x : L) := if x∈Reg then orderedAnnulusRegularParent len label x
    else if h : ∃ y∈Reg, Connect x y then h.choose else label 0
  refine ⟨parent,?_⟩
  intro x hx h
  by_cases hR : x∈Reg
  · have hR' : x∈orderedAnnulusRegularLabels len label := hR
    have hAct : A x := by simpa only [ite_eq_left hR'] using h
    have hd : x≠label 0 := fun hh => hRoot (hh ▸ hx)
    obtain ⟨hY,hRank⟩ := orderedAnnulusWholeRank_regular len label x hR hd
    simpa only [parent,ite_eq_left hR] using ⟨hY,hRank,hA x hx hR hAct⟩
  · have hR' : x∉orderedAnnulusRegularLabels len label := hR
    have hAct : H x := by simpa only [ite_eq_right hR'] using h
    have hE : ∃ y∈Reg, Connect x y := hH x hx hR hAct
    have hy := hE.choose_spec
    simp only [parent,ite_eq_right hR,dite_eq_left hE]
    exact ⟨hy.1,orderedAnnulusWholeRank_attaches len label x hE.choose hR hy.1,hy.2⟩

end TFIMCKG
