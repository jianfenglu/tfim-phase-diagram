module
public import TFIMCKG.OrderedFKShortCountColored
public import TFIMCKG.OrderedFKLocalGeometryStep

/-! Embed the inner disjoint-arm trials into an arbitrary fixed
one-box exterior posterior. Only FK bond events are conditioned;
the original exterior event is preserved at every step. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical BigOperators

variable {E X I : Type*} [Fintype E] [Fintype I] [Nonempty I]

theorem orderedFKReadsOn_mono {S T : Set E} (hST : S⊆T)
    {P : (E→Bool)→Prop} (hP : OrderedFKReadsOn S P) : OrderedFKReadsOn T P :=
  fun w w' he=>hP w w' (fun e hi=>he e (hST hi))

theorem orderedFKReadsOn_and (S : Set E) (P Q : (E→Bool)→Prop)
    (hP : OrderedFKReadsOn S P) (hQ : OrderedFKReadsOn S Q) :
    OrderedFKReadsOn S (fun ω=>P ω∧Q ω) :=
  fun w w' h=>and_congr (hP w w' h) (hQ w w' h)

theorem orderedFKPosterior_sep_bill
    (w : (E→Bool)→ℝ) (hw : ∀ ω,0≤w ω) (A : (E→Bool)→Prop)
    (hA : 0<orderedMeasuredEventMass w A)
    (R : X→Set E) (Fail : X→(E→Bool)→Prop) (S : Finset X) (q : ℝ) (hq : 0≤q)
    (hRead : ∀ x,OrderedFKReadsOn (R x) (Fail x))
    (hAread : ∀ x∈S,OrderedFKReadsOn (R x)ᶜ A)
    (hDisj : ∀ x∈S,∀ y∈S,x≠y→Disjoint (R x) (R y))
    (hOne : ∀ x∈S,∀ P,OrderedFKReadsOn (R x)ᶜ P →
      0<orderedMeasuredEventMass w P →
      orderedMeasuredCondMass w P (Fail x)≤q) :
    ∀ T⊆S,orderedMeasuredEventMass (orderedFKConditionalAtoms w A)
      (fun ω=>∀ x∈T,Fail x ω)≤q^T.card := by
  intro T hSub
  induction T using Finset.induction_on with
  | empty => simpa [orderedMeasuredEventMass] using (orderedFKConditionalAtoms_sum w A hA).le
  | insert x T hx ih =>
    have hxS : x∈S := hSub (Finset.mem_insert_self _ _)
    have hTS : T⊆S := fun y hy=>hSub (Finset.mem_insert_of_mem hy)
    let P₀ (ω : E→Bool) := ∀ y∈T,Fail y ω
    let P (ω : E→Bool) := P₀ ω∧A ω
    have hSep (y : X) (hy : y∈T) : Disjoint (R x) (R y) :=
      hDisj x hxS y (hTS hy) (fun h=>hx (h.symm ▸ hy))
    have hP₀ := orderedFKGeometry_disjoint_comp_measurable R Fail T hRead x hSep
    have hP : OrderedFKReadsOn (R x)ᶜ P :=
      orderedFKReadsOn_and _ P₀ A hP₀ (hAread x hxS)
    have hStep := orderedMeasured_cond_mul_bound w hw P (Fail x) q (hOne x hxS P hP)
    have hDiv := div_le_div_of_nonneg_right hStep hA.le
    rw [mul_div_assoc] at hDiv
    have hStepP :
        orderedMeasuredEventMass (orderedFKConditionalAtoms w A) (fun ω=>Fail x ω∧P₀ ω)≤
        q*orderedMeasuredEventMass (orderedFKConditionalAtoms w A) P₀ := by
      simp only [orderedFKConditionalAtoms_event,orderedMeasuredCondMass]
      simpa only [P,and_assoc] using hDiv
    rw [Finset.card_insert_of_notMem hx,pow_succ']
    simp_rw [Finset.forall_mem_insert]
    exact hStepP.trans (mul_le_mul_of_nonneg_left (ih hTS) hq)

theorem orderedFKPosterior_short_lower_tail
    [MeasurableSpace (E→Bool)] [MeasurableSingletonClass (E→Bool)]
    (w : (E→Bool)→ℝ) (hw : ∀ ω,0≤w ω) (A : (E→Bool)→Prop)
    (hA : 0<orderedMeasuredEventMass w A)
    (R : X→Set E) (Short : X→(E→Bool)→Prop) (S : Finset X) (color : X→I)
    (m : ℝ) (hm : 0≤m) (hm₁ : 3*m/4≤1)
    (hRead : ∀ x,OrderedFKReadsOn (R x) (fun ω=>¬Short x ω))
    (hAread : ∀ x∈S,OrderedFKReadsOn (R x)ᶜ A)
    (hDisj : ∀ x∈S,∀ y∈S,x≠y→ color x=color y→Disjoint (R x) (R y))
    (hOne : ∀ x∈S,∀ P,OrderedFKReadsOn (R x)ᶜ P →
      0<orderedMeasuredEventMass w P →
      orderedMeasuredCondMass w P (fun ω=>¬Short x ω)≤1-3*m/4) :
    orderedMeasuredCondMass w A (fun ω=>orderedFKCount S Short ω≤m*(S.card:ℝ)/2)≤
      Real.exp (-(m*(S.card:ℝ)/(40*(Fintype.card I:ℝ)))) := by
  rw [←orderedFKConditionalAtoms_event w A]
  apply orderedFKShortCount_colored_tail _ (orderedFKConditionalAtoms_nonneg w hw A) Short S color m hm hm₁
  intro i
  have hPart : orderedFKColorPart S color i⊆S := Finset.filter_subset _ _
  apply orderedFKPosterior_sep_bill w hw A hA R
    (fun x ω=>¬Short x ω) (orderedFKColorPart S color i) (1-3*m/4) (by linarith) hRead
  · exact fun x hx=>hAread x (hPart hx)
  · intro x hx y hy hn
    exact hDisj x (hPart hx) y (hPart hy) hn
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  · exact fun x hx=>hOne x (hPart hx)

end TFIMCKG
