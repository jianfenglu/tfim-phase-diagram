module
public import TFIMCKG.DisorderedRosterExecution
public import TFIMCKG.DisorderedInactiveCoins
/-! For a fixed full coin tape, material labels can only live at
open ancestral addresses. This invariant is preserved by the actual
roster scanner, so altering an unused coin cannot affect its result. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
variable {A V X : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]

def disorderedRosterIsLive (live : A→Prop) (L : A→Option V) : Prop :=
  ∀ a v,L a=some v → live a

theorem disorderedRosterErase_live (live : A→Prop) (L : A→Option V)
    (hL : disorderedRosterIsLive live L) (a : A) :
    disorderedRosterIsLive live (disorderedRosterErase L a) := by
  intro k v h
  by_cases hk : k=a
  · simp [disorderedRosterErase,hk] at h
  · exact hL k v (by simpa [disorderedRosterErase,Function.update_of_ne hk] using h)

theorem disorderedRosterBurst_live (live : A→Prop) (L : A→Option V)
    (hL : disorderedRosterIsLive live L) (a : A) {b : ℕ} (e : Fin b↪A)
    (D : Finset V) (he : ∀ i,live (e i)) :
    disorderedRosterIsLive live (disorderedRosterBurst L a e D) := by
  intro k v h
  by_cases hk : ∃ i,e i=k
  · obtain ⟨i,hi⟩ := hk
    exact hi ▸ he i
  · exact disorderedRosterErase_live live L hL a k v (by simpa [disorderedRosterBurst,hk] using h)

theorem disorderedRosterScanner_live (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (hLocal : DisorderedLocalResponse Λ D p) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (t : ℕ) (s : DisorderedRosterState A V X) (coin : Bool)
    (live : A→Prop) (hs : disorderedRosterIsLive live s.labels)
    (h : ∀ a e,schedule t=some (a,e) → live a → coin=true → ∀ i,live (e i)) :
    disorderedRosterIsLive live (disorderedRosterScanner Λ D p hLocal hD schedule t s coin).labels := by
  cases ha : schedule t with
  | none => simpa only [disorderedRosterScanner_noneSchedule Λ D p hLocal hD schedule t s ha coin] using hs
  | some z =>
    obtain ⟨a,e⟩ := z
    cases hx : s.labels a with
    | none => simpa only [disorderedRosterScanner_noLabel Λ D p hLocal hD schedule t s a e ha hx coin] using hs
    | some x =>
      by_cases he : ∀ i,s.labels (e i)=none
      · let z := disorderedRosterTwoBranch Λ D p hLocal hD a e s x hx he
        cases coin
        · have hz : disorderedRosterIsLive live z.val.1.labels := by
            rw [z.2.1]; exact disorderedRosterErase_live live _ hs _
          simpa only [disorderedRosterScanner_someLabel Λ D p hLocal hD schedule t s a e ha x hx,dite_eq_left he,Bool.false_eq_true,ite_false] using hz
        · have hz : disorderedRosterIsLive live z.val.2.labels := by
            rw [z.2.2.1]
            exact disorderedRosterBurst_live live _ hs _ _ _ (h a e ha (hs a x hx) rfl)
          simpa only [disorderedRosterScanner_someLabel Λ D p hLocal hD schedule t s a e ha x hx,dite_eq_left he,ite_true] using hz
      · simpa only [disorderedRosterScanner_someLabel Λ D p hLocal hD schedule t s a e ha x hx,dite_eq_right he] using hs

end TFIMCKG
