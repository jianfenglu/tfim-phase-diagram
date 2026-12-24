module
public import TFIMCKG.OrderedFKComparisonMass

/-! From the literal outside-face tests on a registered local mesh
to the conditional probability in the original ambient graph law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {X E F : Type*} [Fintype X] [Fintype E] [Fintype F]

def orderedFKCompareOuterEvent (e : E↪F) (A : (F→Bool)→Prop) :
    (orderedFKCompareExterior e→Bool)→Prop :=
  fun b=>A (orderedFKCompareFill e (fun _=>false) b)

theorem orderedFKCompare_exterior_denominator (e : E↪F) (s d : F→X) (J : F→ℝ)
    (A : (F→Bool)→Prop) (hA : OrderedFKReadsOn (Set.range e)ᶜ A) :
    orderedFKEventMass s d J A =
      ∑ b, if orderedFKCompareOuterEvent e A b then
        finiteSlicePartition (orderedFKCompareWeight e s d J) b else 0 := by
  rw [orderedFKCompare_mass_pair e s d J A]
  apply Finset.sum_congr rfl
  intro b _
  have h (a : E→Bool) := orderedFKCompare_exterior_reads e A hA a b
  simp_rw [h]
  by_cases hb : orderedFKCompareOuterEvent e A b
  · have hb' : A (orderedFKCompareFill e (fun _=>false) b) := hb
    simp [hb,hb',finiteSlicePartition]
  · have hb' : ¬A (orderedFKCompareFill e (fun _=>false) b) := hb
    simp [hb,hb']

theorem orderedFKCompare_exterior_numerator (e : E↪F) (s d : F→X) (J : F→ℝ)
    (A B : (F→Bool)→Prop) (hA : OrderedFKReadsOn (Set.range e)ᶜ A)
    (B₀ : (E→Bool)→Prop) (hB : ∀ a b,B (orderedFKCompareFill e a b)↔B₀ a) :
    orderedFKEventMass s d J (fun w=>B w∧A w) =
      ∑ b, if orderedFKCompareOuterEvent e A b then
        ∑ a,orderedFKCompareWeight e s d J (a,b)*(if B₀ a then 1 else 0) else 0 := by
  rw [orderedFKCompare_mass_pair e s d J (fun w=>B w∧A w)]
  apply Finset.sum_congr rfl
  intro b _
  have h (a : E→Bool) := orderedFKCompare_exterior_reads e A hA a b
  simp only [hB,h]
  by_cases hb : orderedFKCompareOuterEvent e A b
  · have hb' : A (orderedFKCompareFill e (fun _=>false) b) := hb
    simp only [hb,hb',and_true,if_true]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : B₀ a <;> simp [ha]
  · have hb' : ¬A (orderedFKCompareFill e (fun _=>false) b) := hb
    simp [hb,hb']

theorem orderedFKCompare_exterior_conditional_eq (e : E↪F) (s d : F→X) (J : F→ℝ)
    (hZ : 0<fkFreePartition s d J) (A B : (F→Bool)→Prop)
    (hA : OrderedFKReadsOn (Set.range e)ᶜ A)
    (B₀ : (E→Bool)→Prop) (hB : ∀ a b,B (orderedFKCompareFill e a b)↔B₀ a) :
    orderedMeasuredCondMass (orderedFKNormalizedGeometry s d J) A B =
      finiteExteriorMean (orderedFKCompareWeight e s d J)
        (fun p=>if B₀ p.1 then 1 else 0) (orderedFKCompareOuterEvent e A) := by
  rw [orderedFKMeasuredGeometry_condMass_eq s d J hZ]
  rw [orderedFKCompare_exterior_numerator e s d J A B hA B₀ hB]
  rw [orderedFKCompare_exterior_denominator e s d J A hA]
  rfl

theorem orderedFKCompare_exterior_conditional_le (e : E↪F) (s d : F→X) (J : F→ℝ)
    (hJ : ∀ f,0≤J f) (A B : (F→Bool)→Prop)
    (hA : OrderedFKReadsOn (Set.range e)ᶜ A)
    (B₀ : (E→Bool)→Prop) (hB : ∀ a b,B (orderedFKCompareFill e a b)↔B₀ a)
    (δ : ℝ) (hMass : 0<orderedMeasuredEventMass (orderedFKNormalizedGeometry s d J) A)
    (hOne : ∀ b,orderedFKCompareOuterEvent e A b →
      0<finiteSlicePartition (orderedFKCompareWeight e s d J) b →
      finiteSliceMean (orderedFKCompareWeight e s d J) (fun p=>if B₀ p.1 then 1 else 0) b≤δ) :
    orderedMeasuredCondMass (orderedFKNormalizedGeometry s d J) A B≤δ := by
  have hZ := fkFreePartition_pos s d J hJ
  rw [orderedFKCompare_exterior_conditional_eq e s d J hZ A B hA B₀ hB]
  have hDen := (div_pos_iff_of_pos_right hZ).mp
    (orderedFKMeasuredGeometry_mass_eq s d J A ▸ hMass)
  rw [orderedFKCompare_exterior_denominator e s d J A hA] at hDen
  have hw (p) : 0≤orderedFKCompareWeight e s d J p := by
    cases p with
    | mk a b => rw [orderedFKCompareWeight_eq_ambient]; exact fkFreeBondMarginal_nonneg s d J hJ _
  apply (finiteExteriorMean_mem_Icc _ _ hw _ 0 δ hDen _).2
  intro b hb hbPos
  refine ⟨?_,hOne b hb hbPos⟩
  unfold finiteSliceMean
  apply div_nonneg _ hbPos.le
  apply Finset.sum_nonneg
  intro a _
  apply mul_nonneg (hw (a,b))
  change 0 ≤ (if B₀ a then (1:ℝ) else 0)
  split <;> norm_num

end TFIMCKG
