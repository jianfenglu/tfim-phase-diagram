module
public import TFIMCKG.DisorderedConcreteRoster
/-! Time-window certificate for a genuine breadth-first sweep. A material
slot can be present only between its parent's scheduled time and its
own removal time. Its child slots are therefore fresh when the node
is processed, so the scanner's defensive fallback is never used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {A V X : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]

def DisorderedRosterWindows {b : ℕ} (schedule : ℕ→Option (A×(Fin b↪A)))
    (pending : ℕ→A→Prop) : Prop :=
  (∀ t,schedule t=none → ∀ a,pending t a→pending (t+1) a) ∧
  (∀ t a e,schedule t=some (a,e) →
    (∀ j,¬ pending t (e j)) ∧
    (∀ j,pending (t+1) (e j)) ∧
    (∀ k,k≠a → pending t k→pending (t+1) k))

theorem disorderedRosterScanner_fresh
    {b : ℕ} (schedule : ℕ→Option (A×(Fin b↪A))) (pending : ℕ→A→Prop)
    (hWin : DisorderedRosterWindows schedule pending)
    (t : ℕ) (a : A) (e : Fin b↪A) (hsc : schedule t=some (a,e))
    (s : DisorderedRosterState A V X) (hL : disorderedRosterIsLive (pending t) s.labels) :
    ∀ j,s.labels (e j)=none := by
  intro j
  cases he : s.labels (e j) with
  | none => rfl
  | some x => exact ((hWin.2 t a e hsc).1 j (hL _ x he)).elim

theorem disorderedRosterScanner_pending
    (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (hLocal : DisorderedLocalResponse Λ D p) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (pending : ℕ→A→Prop)
    (hWin : DisorderedRosterWindows schedule pending)
    (t : ℕ) (s : DisorderedRosterState A V X)
    (hL : disorderedRosterIsLive (pending t) s.labels) (coin : Bool) :
    disorderedRosterIsLive (pending (t+1)) (disorderedRosterScanner Λ D p hLocal hD schedule t s coin).labels := by
  cases hsc : schedule t with
  | none =>
    simp only [disorderedRosterScanner_noneSchedule Λ D p hLocal hD schedule t s hsc coin]
    exact fun a x hx=>hWin.1 t hsc a (hL a x hx)
  | some z =>
    obtain ⟨a,e⟩ := z
    obtain ⟨_, hCh, hOther⟩ := hWin.2 t a e hsc
    have hFresh := disorderedRosterScanner_fresh schedule pending hWin t a e hsc s hL
    have hErase : disorderedRosterIsLive (pending (t+1)) (disorderedRosterErase s.labels a) := by
      intro k x hx
      by_cases he : k=a
      · simp [disorderedRosterErase,he] at hx
      · exact hOther k he (hL _ _ (by simpa [disorderedRosterErase,Function.update_of_ne he] using hx))
    cases hAt : s.labels a with
    | none =>
      simp only [disorderedRosterScanner_noLabel Λ D p hLocal hD schedule t s a e hsc hAt coin]
      have he : disorderedRosterErase s.labels a=s.labels := by
        funext j
        by_cases hj : j=a
        · subst j; simp [disorderedRosterErase,hAt]
        · simp [disorderedRosterErase,Function.update_of_ne hj]
      rw [←he]
      exact hErase
    | some x =>
      let z := disorderedRosterTwoBranch Λ D p hLocal hD a e s x hAt hFresh
      cases coin
      · have hZ : disorderedRosterIsLive (pending (t+1)) z.val.1.labels := by rw [z.2.1]; exact hErase
        simpa only [disorderedRosterScanner_someLabel Λ D p hLocal hD schedule t s a e hsc x hAt,dite_eq_left hFresh,Bool.false_eq_true,ite_false] using hZ
      · have hZ : disorderedRosterIsLive (pending (t+1)) z.val.2.labels := by
          rw [z.2.2.1]
          intro k y hy
          by_cases hk : ∃ j,e j=k
          · obtain ⟨j,hj⟩ := hk
            exact hj ▸ hCh j
          · exact hErase _ _ (by simpa [disorderedRosterBurst,hk] using hy)
        simpa only [disorderedRosterScanner_someLabel Λ D p hLocal hD schedule t s a e hsc x hAt,dite_eq_left hFresh,ite_true] using hZ

theorem disorderedExecuteStop_invariant {S : Type*} (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool)
    (ok : ℕ→S→Prop) (hOk : ∀ t s,ok t s → ∀ c,ok (t+1) (next t s c))
    (n t : ℕ) (s : S) (hs : ok t s) (w : Fin n→Bool) :
    ok (disorderedExecuteStop next stop n t s w).1 (disorderedExecuteStop next stop n t s w).2 := by
  induction n generalizing t s with
  | zero => exact hs
  | succ n ih =>
    simp only [disorderedExecuteStop]
    split
    · exact hs
    · exact ih (t+1) (next t s (w 0)) (hOk t s hs _) (Fin.tail w)

end TFIMCKG
