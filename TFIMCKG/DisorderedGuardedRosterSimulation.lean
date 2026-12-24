module
public import TFIMCKG.DisorderedPhysicalRosterGuard
public import TFIMCKG.DisorderedRosterStopPolicy
/-! The zero-functional sweep is used only to track combinatorial labels.
Where the depth/radius invariant permits actual physical resampling, the
two scanners have identical rosters. The real split functions still come
from the complex Gibbs conditional responses, not the auxiliary sweep. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
variable {A V X : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]

theorem disorderedRoster_local_zero (D : V→Finset V) (p : ℝ) :
    DisorderedLocalResponse (X:=X) (0 : ((V→X)→ℝ) →ₗ[ℝ] ℂ) D p := by
  intro S x _ f _ _
  refine ⟨fun _=>0,fun _=>0,fun _=>by norm_num,fun _=>by norm_num,?_,?_,?_⟩
  · intro u v _
    rfl
  · intro u v _
    rfl
  · simp

theorem disorderedGuardedScanner_labels_eq
    (Λ Γ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (allowed : V→Prop) (hLocal : DisorderedGuardedLocalResponse Λ D p allowed)
    (hAux : DisorderedLocalResponse Γ D p) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (t : ℕ) (s q : DisorderedRosterState A V X)
    (coin : Bool) (hLabels : s.labels=q.labels)
    (hSafe : ∀ a e x,schedule t=some (a,e) → q.labels a=some x → allowed x) :
    (disorderedRosterGuardedScanner Λ D p allowed hLocal hD schedule t s coin).labels=
      (disorderedRosterScanner Γ D p hAux hD schedule t q coin).labels := by
  cases hs : schedule t with
  | none => simpa [disorderedRosterGuardedScanner_noneSchedule Λ D p allowed hLocal hD schedule t s hs coin, disorderedRosterScanner_noneSchedule Γ D p hAux hD schedule t q hs coin] using hLabels
  | some z =>
    obtain ⟨a,e⟩ := z
    cases hq : q.labels a with
    | none =>
      have hx : s.labels a=none := by rw [hLabels,hq]
      simpa [disorderedRosterGuardedScanner_noLabel Λ D p allowed hLocal hD schedule t s a e hs hx coin, disorderedRosterScanner_noLabel Γ D p hAux hD schedule t q a e hs hq coin] using hLabels
    | some x =>
      have hx : s.labels a=some x := by rw [hLabels,hq]
      have ha : allowed x := hSafe a e x hs hq
      by_cases hqE : ∀ j,q.labels (e j)=none
      · have hsE : ∀ j,s.labels (e j)=none := by rw [hLabels];exact hqE
        let S := disorderedGuardedTwoBranch Λ D p allowed hLocal hD a e s x hx hsE ha
        let Q := disorderedRosterTwoBranch Γ D p hAux hD a e q x hq hqE
        cases coin
        · have hh : S.val.1.labels=Q.val.1.labels := by rw [S.2.1,Q.2.1,hLabels]
          simpa only [disorderedRosterGuardedScanner_someLabel Λ D p allowed hLocal hD schedule t s a e hs x hx,
            disorderedRosterScanner_someLabel Γ D p hAux hD schedule t q a e hs x hq,
            dite_eq_left hsE,dite_eq_left hqE,dite_eq_left ha,Bool.false_eq_true,ite_false] using hh
        · have hh : S.val.2.labels=Q.val.2.labels := by rw [S.2.2.1,Q.2.2.1,hLabels]
          simpa only [disorderedRosterGuardedScanner_someLabel Λ D p allowed hLocal hD schedule t s a e hs x hx,
            disorderedRosterScanner_someLabel Γ D p hAux hD schedule t q a e hs x hq,
            dite_eq_left hsE,dite_eq_left hqE,dite_eq_left ha,ite_true] using hh
      · have hsE : ¬∀ j,s.labels (e j)=none := by rw [hLabels];exact hqE
        simpa only [disorderedRosterGuardedScanner_someLabel Λ D p allowed hLocal hD schedule t s a e hs x hx,
            disorderedRosterScanner_someLabel Γ D p hAux hD schedule t q a e hs x hq,
          dite_eq_right hsE,dite_eq_right hqE] using hLabels

theorem disorderedGuardedRun_labels_eq
    (Λ Γ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (allowed : V→Prop) (hLocal : DisorderedGuardedLocalResponse Λ D p allowed)
    (hAux : DisorderedLocalResponse Γ D p) {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (s q : DisorderedRosterState A V X)
    (coin : ℕ→Bool) (hLabels : s.labels=q.labels)
    (R : A→V→Prop) (hInitial : disorderedRosterLabelRelation R q.labels)
    (hChild : ∀ t a e,schedule t=some (a,e) →
      ∀ x y,R a x → y∈D x → ∀ j,R (e j) y)
    (hSafe : ∀ t a e x,schedule t=some (a,e) → R a x → allowed x) :
    ∀ t,
      let S := disorderedUnstoppedRun (disorderedRosterGuardedScanner Λ D p allowed hLocal hD schedule) s coin t
      let Q := disorderedUnstoppedRun (disorderedRosterScanner Γ D p hAux hD schedule) q coin t
      S.labels=Q.labels ∧ disorderedRosterLabelRelation R Q.labels := by
  intro t
  induction t with
  | zero => exact ⟨hLabels,hInitial⟩
  | succ t ih =>
    rcases ih with ⟨hL,hR⟩
    let S := disorderedUnstoppedRun (disorderedRosterGuardedScanner Λ D p allowed hLocal hD schedule) s coin t
    let Q := disorderedUnstoppedRun (disorderedRosterScanner Γ D p hAux hD schedule) q coin t
    change (disorderedRosterGuardedScanner Λ D p allowed hLocal hD schedule t S (coin t)).labels=
      (disorderedRosterScanner Γ D p hAux hD schedule t Q (coin t)).labels ∧
      disorderedRosterLabelRelation R
        (disorderedRosterScanner Γ D p hAux hD schedule t Q (coin t)).labels
    exact ⟨disorderedGuardedScanner_labels_eq Λ Γ D p allowed hLocal hAux hD schedule t S Q (coin t) hL
         (fun a e x he hx=>hSafe t a e x he (hR a x hx)),
       disorderedRosterScanner_labelRelation Γ D p hAux hD schedule R hChild t Q hR (coin t)⟩

end TFIMCKG
