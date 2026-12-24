module
public import TFIMCKG.OrderedFKComparisonReindex
public import Mathlib.Logic.Equiv.Prod

/-! The exact conditional expectation on a comparison box, including
its ambient partition normalizer. The finite sum never changes the
mesh, wire law, or the original color quotient. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {X E F : Type*} [Fintype X] [Fintype E] [Fintype F]

def orderedFKCompareConfigEquiv (e : E↪F) :
    ((E→Bool)×(orderedFKCompareExterior e→Bool)) ≃ (F→Bool) :=
  ((Equiv.sumArrowEquivProdArrow E (orderedFKCompareExterior e) Bool).symm).trans
    (Equiv.arrowCongr (orderedFKCompareSplit e) (Equiv.refl Bool))

theorem orderedFKCompareConfigEquiv_apply (e : E↪F)
    (p : (E→Bool)×(orderedFKCompareExterior e→Bool)) :
    orderedFKCompareConfigEquiv e p=orderedFKCompareFill e p.1 p.2 := rfl

def orderedFKCompareWeight (e : E↪F) (s d : F→X) (J : F→ℝ) :
    ((E→Bool)×(orderedFKCompareExterior e→Bool))→ℝ :=
  fkBoundarySliceWeight (s ∘ orderedFKCompareSplit e) (d ∘ orderedFKCompareSplit e)
    (J ∘ orderedFKCompareSplit e)

theorem orderedFKCompareWeight_eq_ambient (e : E↪F) (s d : F→X) (J : F→ℝ)
    (a : E→Bool) (b : orderedFKCompareExterior e→Bool) :
    orderedFKCompareWeight e s d J (a,b)=fkFreeBondMarginal s d J (orderedFKCompareFill e a b) := by
  let f := orderedFKCompareSplit e
  have hFill : orderedFKCompareFill e a b ∘ f=Sum.elim a b := by
    funext x
    simp [orderedFKCompareFill,f,Function.comp_def]
  simpa [orderedFKCompareWeight,fkBoundarySliceWeight,f,hFill] using
    orderedFKMarginal_relabel f s d J (orderedFKCompareFill e a b)

theorem orderedFKCompare_mass_pair (e : E↪F) (s d : F→X) (J : F→ℝ)
    (P : (F→Bool)→Prop) :
    orderedFKEventMass s d J P =
      ∑ b : orderedFKCompareExterior e→Bool, ∑ a : E→Bool,
        if P (orderedFKCompareFill e a b) then orderedFKCompareWeight e s d J (a,b) else 0 := by
  unfold orderedFKEventMass
  rw [← Fintype.sum_prod_type_right' (fun (a : E→Bool) (b : orderedFKCompareExterior e→Bool) =>
    if P (orderedFKCompareFill e a b) then orderedFKCompareWeight e s d J (a,b) else 0)]
  symm
  apply Fintype.sum_equiv (orderedFKCompareConfigEquiv e)
  rintro ⟨a,b⟩
  rw [orderedFKCompareConfigEquiv_apply]
  by_cases h : P (orderedFKCompareFill e a b)
  · simp [h,orderedFKCompareWeight_eq_ambient]
  · simp [h]

theorem orderedFKMeasuredGeometry_mass_eq (s d : F→X) (J : F→ℝ)
    (P : (F→Bool)→Prop) :
    orderedMeasuredEventMass (orderedFKNormalizedGeometry s d J) P =
      orderedFKEventMass s d J P / fkFreePartition s d J := by
  unfold orderedMeasuredEventMass orderedFKEventMass orderedFKNormalizedGeometry
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : P a <;> simp [h]

theorem orderedFKMeasuredGeometry_condMass_eq (s d : F→X) (J : F→ℝ) (hZ : 0<fkFreePartition s d J)
    (A P : (F→Bool)→Prop) :
    orderedMeasuredCondMass (orderedFKNormalizedGeometry s d J) A P =
      orderedFKEventMass s d J (fun w=>P w∧A w) / orderedFKEventMass s d J A := by
  unfold orderedMeasuredCondMass
  simp_rw [orderedFKMeasuredGeometry_mass_eq]
  rw [div_div_div_cancel_right₀ hZ.ne']

end TFIMCKG
