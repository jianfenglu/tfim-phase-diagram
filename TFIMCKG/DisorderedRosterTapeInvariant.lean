module
public import TFIMCKG.DisorderedRosterLiveInvariant
/-! Fixed-tape invariant closure only uses the actual chosen coin in
each slot. Unused differing bits are consequently exact no-ops. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem disorderedExecuteStop_ignoreTape {S : Type*} (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool)
    (R : ℕ→S→Prop) (n t : ℕ) (s : S) (u v : Fin n→Bool) (hs : R t s)
    (hR : ∀ i : Fin n, ∀ x,R (t+i.val) x →
      R (t+i.val+1) (next (t+i.val) x (u i)))
    (hCoin : ∀ i : Fin n, u i≠v i →
      ∀ x,R (t+i.val) x → next (t+i.val) x false=next (t+i.val) x true) :
    disorderedExecuteStop next stop n t s u=disorderedExecuteStop next stop n t s v := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    simp only [disorderedExecuteStop]
    split
    · rfl
    · have hHead : next t s (u 0)=next t s (v 0) := by
        by_cases he : u 0=v 0
        · rw [he]
        · have hh := hCoin 0 he s (by simpa using hs)
          cases hu : u 0 <;> cases hv : v 0 <;> simp_all
      rw [←hHead]
      have hs' : R (t+1) (next t s (u 0)) := by simpa using hR 0 s (by simpa using hs)
      apply ih (t+1) (next t s (u 0)) (Fin.tail u) (Fin.tail v) hs'
      · intro i x hx
        have hn : t+i.succ.val=t+1+i.val := by simp; omega
        change R (t+1+i.val+1) (next (t+1+i.val) x (u i.succ))
        simpa only [hn] using hR i.succ x (by simpa only [hn] using hx)
      · intro i hi x hx
        have hn : t+i.succ.val=t+1+i.val := by simp; omega
        simpa only [hn] using hCoin i.succ hi x (by simpa only [hn] using hx)

open scoped Classical
variable {A V X : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]

theorem disorderedRosterExecute_ignoresUnused (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (hLocal : DisorderedLocalResponse Λ D p) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (stop : ℕ→DisorderedRosterState A V X→Bool)
    (n t : ℕ) (s : DisorderedRosterState A V X) (u v : Fin n→Bool)
    (live : A→Prop) (hInit : disorderedRosterIsLive live s.labels)
    (hChildren : ∀ i : Fin n, ∀ a e,schedule (t+i.val)=some (a,e) →
      live a → u i=true → ∀ j,live (e j))
    (hChange : ∀ i : Fin n, u i≠v i → ∀ a e,schedule (t+i.val)=some (a,e) → ¬live a) :
    disorderedExecuteStop (disorderedRosterScanner Λ D p hLocal hD schedule) stop n t s u =
      disorderedExecuteStop (disorderedRosterScanner Λ D p hLocal hD schedule) stop n t s v := by
  apply disorderedExecuteStop_ignoreTape _ _ (fun _ s=>disorderedRosterIsLive live s.labels)
    n t s u v hInit
  · intro i x hx
    exact disorderedRosterScanner_live Λ D p hLocal hD schedule _ x (u i) live hx (hChildren i)
  · intro i hi s hs
    cases ha : schedule (t+i.val) with
    | none => simp [disorderedRosterScanner,ha]
    | some z =>
      obtain ⟨a,e⟩ := z
      have hInactive := hChange i hi a e ha
      have hEmpty : s.labels a=none := by
        cases hx : s.labels a with
        | none => rfl
        | some y => exact (hInactive (hs a y hx)).elim
      rw [disorderedRosterScanner_noLabel Λ D p hLocal hD schedule _ s a e ha hEmpty,
        disorderedRosterScanner_noLabel Λ D p hLocal hD schedule _ s a e ha hEmpty]
end TFIMCKG
