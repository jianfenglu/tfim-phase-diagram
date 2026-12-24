module
public import TFIMCKG.OrderedFKFinitePhysicalMarkLaw
public import TFIMCKG.OrderedPinnedRationalPhaseExistence

/-! Countable observation code for local bridge/death configurations.
A bridge bit means occupied; a death bit means empty, so positive
bits agree with the physical bridge/death FK partial order.
No infinite-volume measure or code decoding is asserted here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal Topology

abbrev OrderedFKDyadicIndex (Γ : Type) := Γ × ℕ × ℕ

def orderedFKDyadicCell (n i : ℕ) : Set ℝ :=
  Set.Ico ((i:ℝ)/(2:ℝ)^n) (((i:ℝ)+1)/(2:ℝ)^n)

theorem orderedFKDyadicCell_measurable (n i : ℕ) : MeasurableSet (orderedFKDyadicCell n i) :=
  measurableSet_Ico

theorem orderedFKDyadicCell_children (n i : ℕ) :
    orderedFKDyadicCell n i =
      orderedFKDyadicCell (n+1) (2*i) ∪ orderedFKDyadicCell (n+1) (2*i+1) := by
  let d := (2:ℝ)^n
  have hd : 0<d := by unfold d; positivity
  have h₀ : (((2*i:ℕ):ℝ))/(2:ℝ)^(n+1)=(i:ℝ)/d := by
    rw [pow_succ]
    push_cast
    dsimp [d]
    field_simp
  have h₁ : (((2*i:ℕ):ℝ)+1)/(2:ℝ)^(n+1)=(((2*i+1:ℕ):ℝ))/(2:ℝ)^(n+1) := by
    push_cast
    ring
  have h₂ : (((2*i+1:ℕ):ℝ)+1)/(2:ℝ)^(n+1)=((i:ℝ)+1)/d := by
    rw [pow_succ]
    push_cast
    field_simp
    <;> ring
  unfold orderedFKDyadicCell
  rw [h₀,←h₁,h₂]
  ext t
  change ((i:ℝ)/d≤t ∧ t<((i:ℝ)+1)/d) ↔
    (((i:ℝ)/d≤t ∧ t<(((2*i:ℕ):ℝ)+1)/(2:ℝ)^(n+1)) ∨
      ((((2*i:ℕ):ℝ)+1)/(2:ℝ)^(n+1)≤t ∧ t<((i:ℝ)+1)/d))
  constructor
  · rintro ⟨hlt,htr⟩
    by_cases h : t<(((2*i:ℕ):ℝ)+1)/(2:ℝ)^(n+1)
    · exact Or.inl ⟨hlt,h⟩
    · exact Or.inr ⟨le_of_not_gt h,htr⟩
  · have h₃ : (i:ℝ)/d ≤ (((2*i:ℕ):ℝ)+1)/(2:ℝ)^(n+1) := by
      rw [←h₀]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h₄ : (((2*i:ℕ):ℝ)+1)/(2:ℝ)^(n+1) ≤ ((i:ℝ)+1)/d := by
      rw [←h₂]
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast
      linarith
    rintro (h|h)
    · exact ⟨h.1,h.2.trans_le h₄⟩
    · exact ⟨h₃.trans h.1,h.2⟩

section MarkCode
variable {A Γ : Type} [MeasurableSpace A] [MeasurableSpace Γ]
variable [MeasurableSingletonClass Γ]

def orderedFKMarkOccupies (tag : A→Γ) (w : PoissonIIDMarks (A×ℝ)) (z : OrderedFKDyadicIndex Γ) : Prop :=
  ∃ j : Fin w.1, tag (w.2 j).1=z.1 ∧ (w.2 j).2∈orderedFKDyadicCell z.2.1 z.2.2

def orderedFKDyadicOpenCode (tag : A→Γ) (isDeath : Γ→Bool) (w : PoissonIIDMarks (A×ℝ)) :
    OrderedFKDyadicIndex Γ→Bool :=
  fun z=>if isDeath z.1 then !(decide (orderedFKMarkOccupies tag w z))
    else decide (orderedFKMarkOccupies tag w z)

theorem orderedFKMarkOccupies_measurable (tag : A→Γ) (ht : Measurable tag) (z : OrderedFKDyadicIndex Γ) :
    MeasurableSet {w : PoissonIIDMarks (A×ℝ) | orderedFKMarkOccupies tag w z} := by
  have h : Measurable (fun w : PoissonIIDMarks (A×ℝ)=>decide (orderedFKMarkOccupies tag w z)) := by
    apply (measurable_markList_iff _).mpr
    intro k
    apply measurable_to_countable'
    intro b
    have hT : MeasurableSet {w : Fin k→A×ℝ | ∃ j : Fin k,
        tag (w j).1=z.1 ∧ (w j).2∈orderedFKDyadicCell z.2.1 z.2.2} := by
      have he : {w : Fin k→A×ℝ | ∃ j : Fin k,
          tag (w j).1=z.1 ∧ (w j).2∈orderedFKDyadicCell z.2.1 z.2.2} =
          ⋃ j : Fin k,{w | tag (w j).1=z.1}∩{w | (w j).2∈orderedFKDyadicCell z.2.1 z.2.2} := by
        ext w; simp
      rw [he]
      exact MeasurableSet.iUnion (fun j=>
        ((ht.comp (measurable_fst.comp (measurable_pi_apply j))) (measurableSet_singleton z.1)).inter
        ((measurable_snd.comp (measurable_pi_apply j)) (orderedFKDyadicCell_measurable z.2.1 z.2.2)))
    cases b
    · convert hT.compl using 1
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_setOf_eq,
        Function.comp_apply, orderedFKMarkOccupies]
      exact @decide_eq_false_iff_not _ _
    · convert hT using 1
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq,
        Function.comp_apply, orderedFKMarkOccupies]
      exact Iff.of_eq (@decide_eq_true_eq (∃ j : Fin k, tag (w j).1=z.1 ∧ (w j).2∈orderedFKDyadicCell z.2.1 z.2.2) (Classical.propDecidable _))
  convert h (measurableSet_singleton true) using 1
  ext w
  simp

theorem orderedFKDyadicOpenCode_measurable (tag : A→Γ) (ht : Measurable tag) (isDeath : Γ→Bool) :
    Measurable (orderedFKDyadicOpenCode tag isDeath) := by
  apply Measurable.of_eval
  intro z
  have h : Measurable (fun w=>decide (orderedFKMarkOccupies tag w z)) :=
    by
      convert (measurable_const.ite (orderedFKMarkOccupies_measurable tag ht z) measurable_const :
        Measurable (fun w=>if orderedFKMarkOccupies tag w z then true else false)) using 1
      funext w
      by_cases he : orderedFKMarkOccupies tag w z <;> simp [he]
  unfold orderedFKDyadicOpenCode
  cases isDeath z.1
  · exact h
  · exact (measurable_of_countable Bool.not).comp h

def OrderedFKDyadicConsistent {Γ : Type} (isDeath : Γ→Bool)
    (X : OrderedFKDyadicIndex Γ→Bool) : Prop :=
  ∀ tag n i, X (tag,n,i)=
    if isDeath tag then X (tag,n+1,2*i) && X (tag,n+1,2*i+1)
    else X (tag,n+1,2*i) || X (tag,n+1,2*i+1)

theorem orderedFKDyadicOpenCode_consistent (tag : A→Γ) (isDeath : Γ→Bool)
    (w : PoissonIIDMarks (A×ℝ)) :
    OrderedFKDyadicConsistent isDeath (orderedFKDyadicOpenCode tag isDeath w) := by
  intro a n i
  have h : orderedFKMarkOccupies tag w (a,n,i) ↔
      orderedFKMarkOccupies tag w (a,n+1,2*i) ∨ orderedFKMarkOccupies tag w (a,n+1,2*i+1) := by
    unfold orderedFKMarkOccupies
    rw [orderedFKDyadicCell_children]
    simp [and_or_left,exists_or]
  by_cases p : orderedFKMarkOccupies tag w (a,n+1,2*i) <;>
    by_cases q : orderedFKMarkOccupies tag w (a,n+1,2*i+1) <;>
    cases e : isDeath a <;>
    simp [orderedFKDyadicOpenCode,e,p,q,h]

end MarkCode
end TFIMCKG
