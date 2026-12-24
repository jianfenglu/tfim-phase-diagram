module
public import TFIMCKG.OrderedAnnulusAdaptedCore

/-! Transport a genuine short-annular trial into the common ambient
box. The larger graph may carry arbitrary additional nonnegative
couplings; the trial still reads only its embedded fresh bonds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {E F V W : Type*} [Fintype E] [Fintype F] [Fintype V] [Fintype W]

theorem orderedFKWeightedEvent_embed_closed
    (v : V ↪ W) (e : E ↪ F) (s d : E → V) (S D : F → W) (J : E → ℝ) (K : F → ℝ)
    (hK : ∀ a, 0 ≤ K a)
    (hI : ∀ a, (v (s a)=S (e a) ∧ v (d a)=D (e a)) ∨ (v (s a)=D (e a) ∧ v (d a)=S (e a)))
    (hJ : ∀ a, J a=K (e a))
    (A : (E → Bool) → Prop) (hA : ∀ ⦃a b⦄, a ≤ b → A a → A b) :
    orderedFKWeightedEvent (fkFreeBondMarginal s d J) A ≤
      orderedFKWeightedEvent (fkFreeBondMarginal S D K) (fun ω => A (ω ∘ e)) := by
  let S' := Sum.elim S (Empty.elim : Empty → W)
  let D' := Sum.elim D (Empty.elim : Empty → W)
  let K' := Sum.elim K (Empty.elim : Empty → ℝ)
  have hQ (a) : 0 ≤ K' a := by
    rcases a with a|a
    · exact hK a
    · exact a.elim
  have hZ : 0 < finiteSlicePartition (fkBoundarySliceWeight S' D' K') (Empty.elim : Empty → Bool) := by
    unfold finiteSlicePartition
    simp only [S',D',K',orderedFKBoundarySlice_empty_eq]
    exact fkFreePartition_pos S D K hK
  have h := orderedFKExteriorSlice_embedded_ge v e s d S' D' J K' hQ hI hJ
    Empty.elim hZ A hA
  simpa only [S',D',K',orderedFKBoundarySlice_empty_eq] using h

theorem orderedFKUniformTrial_ambient_of_cutoff
    (v : V ↪ W) (e : E ↪ F)
    (s d : E → V) (S D : F → W) (J : E → ℝ) (K : F → ℝ)
    (hK : ∀ a, 0 ≤ K a)
    (hI : ∀ a, (v (s a)=S (e a) ∧ v (d a)=D (e a)) ∨ (v (s a)=D (e a) ∧ v (d a)=S (e a)))
    (hJ : ∀ a, J a=K (e a))
    (T : Finset E) (A : (E → Bool) → Prop)
    (hSupport : orderedFKEventSupport T A) (hA : ∀ ⦃a b⦄, a ≤ b → A a → A b)
    (r : ℝ) (hRate : r ≤ orderedFKWeightedEvent (fkFreeBondMarginal s d (orderedFKStrengthCut T J)) A) :
    orderedFKUniformTrial S D K (T.map e) (fun ω => A (ω ∘ e)) r := by
  let U := T.map e
  let P (ω : F → Bool) := A (ω ∘ e)
  have hSupp' : orderedFKEventSupport U P := by
    intro f hf u c
    apply orderedFKDoesNotRead_agree A Tᶜ
    · intro a ha
      exact hSupport a (by simpa using ha)
    · intro a ha
      have ha' : a ∈ T := by simpa using ha
      have hne : e a ≠ f := by
        intro h
        exact hf (Finset.mem_map.mpr ⟨a,ha',h⟩)
      change @Function.update _ _ (fun x y => Classical.propDecidable (x=y)) u f c (e a) = u (e a)
      exact @Function.update_of_ne _ _ (fun x y => Classical.propDecidable (x=y)) _ _ hne c u
  have hCut (a : E) : orderedFKStrengthCut T J a = orderedFKStrengthCut U K (e a) := by
    have hM : e a ∈ U ↔ a ∈ T := by
      constructor
      · intro h
        obtain ⟨b,hb,h⟩ := Finset.mem_map.mp h
        exact (e.injective h) ▸ hb
      · intro h
        exact Finset.mem_map.mpr ⟨a,h,rfl⟩
    unfold orderedFKStrengthCut
    by_cases hm : a∈T <;> simp [hm,hM,hJ]
  have hCutK (a : F) : 0 ≤ orderedFKStrengthCut U K a := by
    unfold orderedFKStrengthCut
    split
    · exact hK a
    · exact le_rfl
  have h := orderedFKWeightedEvent_embed_closed v e s d S D (orderedFKStrengthCut T J)
    (orderedFKStrengthCut U K) hCutK hI hCut A hA
  exact orderedFKUniformTrial_of_cutoff_support S D K hK U P hSupp'
    (by intro a b hab; exact hA (fun x => hab (e x))) r (hRate.trans h)

end TFIMCKG
