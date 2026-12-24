module
public import TFIMCKG.OrderedAnnulusProfileIteration

/-! Literal increasing outer-region edge exposure on a common ambient
graph, with exact projection of earlier profile values. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {E V : Type*}

def orderedAnnulusRegionalEdges (s d : E → V) (R : V → Prop) :=
  {e : E // R (s e) ∧ R (d e)}

def orderedAnnulusRegionalProfile (s d : E → V) (R : V → Prop) (ω : E → Bool) :
    orderedAnnulusRegionalEdges s d R → Bool :=
  fun e => ω e.val

def orderedAnnulusProfileProject (s d : E → V) {R T : V → Prop}
    (h : ∀ v, R v → T v) (p : orderedAnnulusRegionalEdges s d T → Bool) :
    orderedAnnulusRegionalEdges s d R → Bool :=
  fun e => p ⟨e.val,h _ e.property.1,h _ e.property.2⟩

theorem orderedAnnulusProfileProject_exposure (s d : E → V) {R T : V → Prop}
    (h : ∀ v, R v → T v) (ω : E → Bool) :
    orderedAnnulusProfileProject s d h (orderedAnnulusRegionalProfile s d T ω) =
      orderedAnnulusRegionalProfile s d R ω := rfl

theorem orderedAnnulusRegionalProfile_unread (s d : E → V) (R : V → Prop)
    (e : E) (he : ¬(R (s e) ∧ R (d e)))
    (x : orderedAnnulusRegionalEdges s d R → Bool) :
    orderedFKDoesNotRead (fun ω => orderedAnnulusRegionalProfile s d R ω=x) e := by
  intro ω c
  have heq : orderedAnnulusRegionalProfile s d R
      (@Function.update _ _ (fun a b => Classical.propDecidable (a=b)) ω e c) =
      orderedAnnulusRegionalProfile s d R ω := by
    funext a
    have hne : a.val ≠ e := fun h => he (h ▸ a.property)
    exact @Function.update_of_ne _ _ (fun a b => Classical.propDecidable (a=b)) _ _ hne c ω
  change (orderedAnnulusRegionalProfile s d R
      (@Function.update _ _ (fun a b => Classical.propDecidable (a=b)) ω e c) = x) ↔
    orderedAnnulusRegionalProfile s d R ω = x
  simp [heq]

def orderedAnnulusOuterStage (radius : V → ℕ) (j₀ width step : ℕ) (v : V) : Prop :=
  j₀-step*width ≤ radius v

theorem orderedAnnulusOuterStage_mono (radius : V → ℕ) (j₀ width : ℕ) :
    ∀ i j : ℕ, i ≤ j → ∀ v, orderedAnnulusOuterStage radius j₀ width i v →
      orderedAnnulusOuterStage radius j₀ width j v := by
  intro i j hij v hv
  have hm := Nat.mul_le_mul_right width hij
  unfold orderedAnnulusOuterStage at *
  omega

theorem orderedAnnulusOuterStage_profiles_nested (s d : E → V) (radius : V → ℕ)
    (j₀ width i j : ℕ) (h : i < j) (a : E → Bool) :
    orderedAnnulusProfileProject s d
      (orderedAnnulusOuterStage_mono radius j₀ width i j h.le)
      (orderedAnnulusRegionalProfile s d (orderedAnnulusOuterStage radius j₀ width j) a) =
    orderedAnnulusRegionalProfile s d (orderedAnnulusOuterStage radius j₀ width i) a := rfl

end TFIMCKG
