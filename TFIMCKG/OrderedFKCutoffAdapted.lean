module
public import TFIMCKG.OrderedFKCutoffTrial

/-! A genuine cutoff bound on the finite edge footprint supplies
a uniform adapted trial under the untouched full FK law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {F V : Type*} [Fintype F] [Fintype V]

def orderedFKStrengthCut (S : Finset F) (J : F → ℝ) (e : F) : ℝ :=
  if e ∈ S then J e else 0

private theorem orderedFKWeightedEvent_as_mass_aux {X : Type*} [Fintype X]
    (s d : X → V) (J : X → ℝ) (P : (X → Bool) → Prop) :
    orderedFKWeightedEvent (fkFreeBondMarginal s d J) P =
      orderedFKEventMass s d J P / orderedFKEventMass s d J (fun _ => True) := by
  unfold orderedFKWeightedEvent orderedFKEventMass
  simp only [ite_true]

private theorem orderedFKWeightedEvent_relabel {X : Type*} [Fintype X]
    (f : X ≃ F) (s d : F → V) (J : F → ℝ) (A : (F → Bool) → Prop) :
    orderedFKWeightedEvent (fkFreeBondMarginal (s ∘ f) (d ∘ f) (J ∘ f))
        (fun a => A (a ∘ f.symm)) =
      orderedFKWeightedEvent (fkFreeBondMarginal s d J) A := by
  rw [orderedFKWeightedEvent_as_mass_aux,orderedFKWeightedEvent_as_mass_aux,orderedFKEventMass_relabel]
  have hT := orderedFKEventMass_relabel f s d J (fun _ => True)
  exact congrArg ((orderedFKEventMass s d J A) / ·) hT

theorem orderedFKUniformTrial_of_cutoff_support
    (s d : F → V) (J : F → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (S : Finset F) (P : (F → Bool) → Prop) (hP : orderedFKEventSupport S P)
    (hMono : ∀ ⦃u v⦄, u ≤ v → P u → P v)
    (r : ℝ) (hr : r ≤ orderedFKWeightedEvent (fkFreeBondMarginal s d (orderedFKStrengthCut S J)) P) :
    orderedFKUniformTrial s d J S P r := by
  let E := {e : F // e ∈ S}
  let G := {e : F // e ∉ S}
  let f : E ⊕ G ≃ F := Equiv.sumCompl (· ∈ S)
  let off (a : E → Bool) (e : F) : Bool := if h : e ∈ S then a ⟨e,h⟩ else false
  let P₀ (a : E → Bool) := P (off a)
  let P' (a : E ⊕ G → Bool) := P₀ (fun e => a (.inl e))
  have hF₁ (e : E) : f (.inl e) = e.val := rfl
  have hF₂ (e : G) : f (.inr e) = e.val := rfl
  have hF₃ (e : E) : f.symm e.val = .inl e := f.symm_apply_apply (.inl e)
  have hPush (a : E ⊕ G → Bool) : P' a ↔ P (a ∘ f.symm) := by
    change P (off (fun e => a (.inl e))) ↔ P (a ∘ f.symm)
    refine orderedFKDoesNotRead_agree P Sᶜ ?_ ?_
    · intro e he
      apply hP e
      simpa using he
    · intro e he
      have hg : e ∈ S := by simpa using he
      have hi := hF₃ ⟨e,hg⟩
      change (if h : e ∈ S then a (.inl ⟨e,h⟩) else false) = a (f.symm e)
      simp [hg,hi]
  have hP' : P' = (fun a => P (a ∘ f.symm)) := funext (fun a => propext (hPush a))
  have hQ : (orderedFKStrengthCut S J) ∘ f = orderedFKZeroExterior (J ∘ f) := by
    funext e
    rcases e with e|e
    · simp [Function.comp_def,hF₁,orderedFKStrengthCut,orderedFKZeroExterior,e.property]
    · simp [Function.comp_def,hF₂,orderedFKStrengthCut,orderedFKZeroExterior,e.property]
  have hCut : r ≤ orderedFKWeightedEvent
      (fkFreeBondMarginal (s ∘ f) (d ∘ f) (orderedFKZeroExterior (J ∘ f))) P' := by
    rw [hP',← hQ,orderedFKWeightedEvent_relabel]
    exact hr
  have hM : ∀ ⦃u v : E → Bool⦄, u ≤ v → P₀ u → P₀ v := by
    intro u v huv hp
    apply hMono _ hp
    intro e
    by_cases he : e∈S
    · simpa [off,he] using huv ⟨e,he⟩
    · simp [off,he]
  have h := orderedFKUniformTrial_of_cutoff_free (s ∘ f) (d ∘ f) (J ∘ f)
    (fun e => hJ (f e)) P₀ hM r hCut
  intro A hA
  let A' (a : E ⊕ G → Bool) := A (a ∘ f.symm)
  have hA' (e : E ⊕ G) (he : e ∈ orderedFKLeftSupport E G) : orderedFKDoesNotRead A' e := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    intro a c
    apply orderedFKDoesNotRead_agree A ({i.val} : Finset F)
    · intro z hz
      have hz' : z=i.val := by simpa using hz
      rw [hz']
      exact hA i.val i.property
    · intro z hz
      have hn : z≠i.val := by simpa using hz
      have hn' : f.symm z ≠ .inl i := by
        intro hh
        have h0 := congrArg f hh
        exact hn (by simpa [hF₁] using h0)
      change @Function.update _ _ (fun u v => Classical.propDecidable (u=v)) a
        (.inl i) c (f.symm z) = a (f.symm z)
      exact @Function.update_of_ne _ _ (fun u v => Classical.propDecidable (u=v)) _ _ hn' c a
  have hEst := h A' hA'
  change r * orderedFKEventMass (s ∘ f) (d ∘ f) (J ∘ f) A' ≤
    orderedFKEventMass (s ∘ f) (d ∘ f) (J ∘ f) (fun a => A' a ∧ P' a) at hEst
  change r * orderedFKEventMass (s ∘ f) (d ∘ f) (J ∘ f) (fun a => A (a ∘ f.symm)) ≤ _ at hEst
  rw [hP',orderedFKEventMass_relabel] at hEst
  have hL := orderedFKEventMass_relabel f s d J (fun a => A a ∧ P a)
  rw [← hL]
  exact hEst

end TFIMCKG
