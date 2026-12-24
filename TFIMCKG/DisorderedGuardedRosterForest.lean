module
public import TFIMCKG.DisorderedGuardedRosterSimulation
public import TFIMCKG.DisorderedConcreteRoster
/-! The guarded Gibbs sweep descends exactly from the full coin tape
to the padded Galton--Watson forest. Guard skips are genuine no-ops,
so this quotient does not require the separate geometry certification. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {A V X : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]

theorem disorderedGuardedScanner_live
    (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (allowed : V→Prop) (hLocal : DisorderedGuardedLocalResponse Λ D p allowed)
    {b : ℕ} (hD : ∀ x,(D x).card≤b)
    (schedule : ℕ→Option (A×(Fin b↪A))) (t : ℕ) (s : DisorderedRosterState A V X)
    (coin : Bool) (live : A→Prop) (hLive : disorderedRosterIsLive live s.labels)
    (hChild : ∀ a e,schedule t=some (a,e) → live a → coin=true → ∀ j,live (e j)) :
    disorderedRosterIsLive live (disorderedRosterGuardedScanner Λ D p allowed hLocal hD schedule t s coin).labels := by
  cases hs : schedule t with
  | none => simpa [disorderedRosterGuardedScanner_noneSchedule Λ D p allowed hLocal hD schedule t s hs coin] using hLive
  | some z =>
    obtain ⟨a,e⟩ := z
    cases hx : s.labels a with
    | none => simpa [disorderedRosterGuardedScanner_noLabel Λ D p allowed hLocal hD schedule t s a e hs hx coin] using hLive
    | some x =>
      by_cases ha : allowed x
      · let hZero := disorderedRoster_local_zero (X:=X) D p
        have hStep := disorderedGuardedScanner_labels_eq Λ 0 D p allowed hLocal hZero hD schedule t s s coin rfl
          (fun u v y h hY=>by
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans h))
            have he : x=y := Option.some.inj (hx.symm.trans hY)
            exact he ▸ ha)
        rw [hStep]
        exact disorderedRosterScanner_live 0 D p hZero hD schedule t s coin live hLive hChild
      · by_cases he : ∀ i,s.labels (e i)=none
        · simpa only [disorderedRosterGuardedScanner_someLabel Λ D p allowed hLocal hD schedule t s a e hs x hx,dite_eq_left he,dite_eq_right ha] using hLive
        · simpa only [disorderedRosterGuardedScanner_someLabel Λ D p allowed hLocal hD schedule t s a e hs x hx,dite_eq_right he] using hLive

theorem disorderedGuardedRosterStopped_forest_average
    (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (allowed : V→Prop) (hLocal : DisorderedGuardedLocalResponse Λ D p allowed)
    (b n k : ℕ) (hD : ∀ x,(D x).card≤b)
    (e : Fin (Fintype.card (DisorderedForestAddress b n k)) ≃ DisorderedForestAddress b n k)
    (schedule : ℕ→Option (A×(Fin b↪A))) (stop : ℕ→DisorderedRosterState A V X→Bool)
    (t : ℕ) (s : DisorderedRosterState A V X)
    (live : DisorderedGWCoinsForest b n k→A→Prop)
    (hInit : ∀ w,disorderedRosterIsLive (live w) s.labels)
    (hActive : ∀ w i a child,schedule (t+i.val)=some (a,child) → live w a →
      disorderedGWAddressLive b n (disorderedGWCoinsForestTree b n k w (e i).1) (e i).2=true)
    (hChild : ∀ w i a child,schedule (t+i.val)=some (a,child) → live w a →
      disorderedGWForestScheduledTape b n k e w i=true → ∀ j,live w (child j)) :
    let N := Fintype.card (DisorderedForestAddress b n k)
    let step := disorderedRosterGuardedScanner Λ D p allowed hLocal hD schedule
    let path (w : DisorderedGWCoinsForest b n k) :=
      disorderedExecuteStop step stop N t s (disorderedGWForestScheduledTape b n k e w)
    ∃ F : DisorderedGWForest b n k→ℂ,
      (∀ w,F (disorderedGWCoinsForestTree b n k w)=Λ (path w).2.test) ∧
      Λ s.test=∑ u,(disorderedGWForestWeight b n k p u:ℂ)*F u := by
  intro N step path
  apply disorderedStoppedObservable_forest_realized b n k p e step stop (fun _ s=>Λ s.test)
    (fun j x=>disorderedRosterGuardedScanner_exact Λ D p allowed hLocal hD schedule j x) t s
  intro u v hProj
  have hStop : path u=path v := by
    apply disorderedExecuteStop_ignoreTape _ _ (fun _ s=>disorderedRosterIsLive (live u) s.labels)
      N t s _ _ (hInit u)
    · intro i x hx
      exact disorderedGuardedScanner_live Λ D p allowed hLocal hD schedule _ x
        (disorderedGWForestScheduledTape b n k e u i) (live u) hx (hChild u i)
    · intro i hDiff s hs
      cases ha : schedule (t+i.val) with
      | none => simp [step,disorderedRosterGuardedScanner_noneSchedule Λ D p allowed hLocal hD schedule _ s ha]
      | some z =>
        obtain ⟨a,child⟩ := z
        have hInactive : ¬live u a := by
          intro hL
          have hSub := congrFun hProj (e i).1
          exact hDiff (disorderedGWCoins_eq_of_live b n (u (e i).1) (v (e i).1) hSub (e i).2
            (hActive u i a child ha hL))
        have hEmpty : s.labels a=none := by
          cases hx : s.labels a with
          | none => rfl
          | some y => exact (hInactive (hs a y hx)).elim
        simp [step,disorderedRosterGuardedScanner_noLabel Λ D p allowed hLocal hD schedule _ s a child ha hEmpty]
  change Λ (path u).2.test=Λ (path v).2.test
  rw [hStop]

omit [Fintype A] [DecidableEq A] in
theorem disorderedGuardedConcreteRoster_forest_average
    (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (allowed : V→Prop) (hLocal : DisorderedGuardedLocalResponse Λ D p allowed) (b n k : ℕ) (hD : ∀ x,(D x).card≤b)
    (e : Fin (Fintype.card (DisorderedForestAddress b n k))≃DisorderedForestAddress b n k)
    (stop : ℕ→DisorderedRosterState (DisorderedMaterialAddress b n k) V X→Bool)
    (s : DisorderedRosterState (DisorderedMaterialAddress b n k) V X)
    (hRoot : ∀ a x,s.labels a=some x→a.2.1.val=0) :
    let schedule := disorderedActualSchedule b n k e
    let step := disorderedRosterGuardedScanner Λ D p allowed hLocal hD schedule
    let path (w : DisorderedGWCoinsForest b n k) :=
      disorderedExecuteStop step stop (Fintype.card (DisorderedForestAddress b n k)) 0 s
        (disorderedGWForestScheduledTape b n k e w)
    ∃ F : DisorderedGWForest b n k→ℂ,
      (∀ w,F (disorderedGWCoinsForestTree b n k w)=Λ (path w).2.test) ∧
      Λ s.test=∑ u,(disorderedGWForestWeight b n k p u:ℂ)*F u := by
  intro schedule step path
  apply disorderedGuardedRosterStopped_forest_average Λ D p allowed hLocal b n k hD e schedule stop 0 s
    disorderedMaterialSlotLive
  · intro w a x hx
    rcases a with ⟨i,j,q⟩
    have hj : j.val=0 := hRoot _ _ hx
    have hj' : j=0 := Fin.ext hj
    subst j
    cases n <;> rfl
  · intro w i a child hsc hl
    simp only [zero_add,schedule,disorderedActualSchedule_at] at hsc
    have hE := Option.some.inj hsc
    have ha : disorderedMaterialOfInternal (e i)=a := congrArg Prod.fst hE
    subst a
    exact (disorderedMaterial_internal_live w (e i)).1 hl
  · intro w i a child hsc hl hcoin j
    simp only [zero_add,schedule,disorderedActualSchedule_at] at hsc
    have hE := Option.some.inj hsc
    have ha : disorderedMaterialOfInternal (e i)=a := congrArg Prod.fst hE
    have hc : disorderedMaterialChild (e i)=child := congrArg Prod.snd hE
    subst a child
    exact disorderedMaterial_child_live w (e i) j hl hcoin

end TFIMCKG
