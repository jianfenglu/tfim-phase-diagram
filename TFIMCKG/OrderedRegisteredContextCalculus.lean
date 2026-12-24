module
public import TFIMCKG.OrderedFKRegisteredSlice
public import TFIMCKG.OrderedFKOneBoxBudget

/-! Probability calculations use an abstract carrier and an exact registered
normalized law. No finite enumeration of the actual Trotter graph is
unfolded when composing the tests. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

universe u
variable {V W E F : Type u} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

def orderedRegisteredCondSupport
    (U D : F→W) (Q : F→ℝ) (A : (F→Bool)→Prop) : Prop :=
  0<orderedMeasuredEventMass (orderedFKNormalizedGeometry U D Q) A

def orderedRegisteredCondTest
    (U D : F→W) (Q : F→ℝ) (A B : (F→Bool)→Prop) (δ : ℝ) : Prop :=
  orderedMeasuredCondMass (orderedFKNormalizedGeometry U D Q) A B≤δ

theorem orderedRegistered_condTest_of_wire_and_sub
    (U D : F→W) (Q : F→ℝ) (hQ : ∀ e,0≤Q e)
    (s d : E→V) (J : E→ℝ) (C : OrderedFKRegisteredSlice U D Q s d J)
    (A B : (F→Bool)→Prop) (H : (E→Bool)→Prop) (δ : ℝ)
    (hA : OrderedFKReadsOn (Set.range C.e)ᶜ A) (hA₀ : orderedRegisteredCondSupport U D Q A)
    (hH : OrderedUniformWireUpper s d J (orderedRegisteredIndicator H) δ)
    (hSub : ∀ w,B w→H (w∘C.e)) :
    orderedRegisteredCondTest U D Q A B δ := by
  let μ := orderedFKNormalizedGeometry U D Q
  have hμ : ∀ w,0≤μ w := fun w=>div_nonneg
    (fkFreeBondMarginal_nonneg U D Q hQ w) (fkFreePartition_pos U D Q hQ).le
  have hEq : ∀ a b,H (orderedFKCompareFill C.e a b∘C.e)↔H a := by
    intro a b
    rw [show orderedFKCompareFill C.e a b∘C.e=a from funext (orderedFKCompareFill_left C.e a b)]
  have hUpper := orderedFKRegisteredSlice_conditionalUpper U D Q hQ s d J C A (fun w=>H (w∘C.e))
    hA H hEq δ hA₀ hH
  exact (orderedMeasured_condMass_mono μ hμ A hA₀ hSub).trans hUpper

theorem orderedRegistered_condTest_imp
    (U D : F→W) (Q : F→ℝ) (hQ : ∀ e,0≤Q e)
    (A B C : (F→Bool)→Prop) (δ : ℝ) (hA : orderedRegisteredCondSupport U D Q A)
    (hSub : ∀ w,B w→C w) (hC : orderedRegisteredCondTest U D Q A C δ) :
    orderedRegisteredCondTest U D Q A B δ := by
  let μ := orderedFKNormalizedGeometry U D Q
  have hμ : ∀ w,0≤μ w := fun w=>div_nonneg
    (fkFreeBondMarginal_nonneg U D Q hQ w) (fkFreePartition_pos U D Q hQ).le
  exact (orderedMeasured_condMass_mono μ hμ A hA hSub).trans hC

end TFIMCKG
