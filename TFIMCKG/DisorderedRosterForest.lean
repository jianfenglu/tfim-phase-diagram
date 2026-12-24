module
public import TFIMCKG.DisorderedRosterTapeInvariant
public import TFIMCKG.DisorderedCoinChild
/-! Realize the material scanner's exact signed Gibbs readout as an
average under the actual GW forest. Geometry enters only through
scheduled-parent and child-slot incidence. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {A V X : Type*} [Fintype A] [DecidableEq A] [DecidableEq V]

theorem disorderedRosterStopped_forest_average
    (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    (hLocal : DisorderedLocalResponse Λ D p) (b n k : ℕ) (hD : ∀ x,(D x).card≤b)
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
    let step := disorderedRosterScanner Λ D p hLocal hD schedule
    let path (w : DisorderedGWCoinsForest b n k) :=
      disorderedExecuteStop step stop N t s (disorderedGWForestScheduledTape b n k e w)
    ∃ F : DisorderedGWForest b n k→ℂ,
      (∀ w,F (disorderedGWCoinsForestTree b n k w)=Λ (path w).2.test) ∧
      Λ s.test=∑ u,(disorderedGWForestWeight b n k p u:ℂ)*F u := by
  intro N step path
  apply disorderedStoppedObservable_forest_realized b n k p e step stop (fun _ s=>Λ s.test)
    (fun j x=>disorderedRosterScanner_exact Λ D p hLocal hD schedule j x) t s
  intro u v hProj
  have hStop : path u=path v := by
    apply disorderedRosterExecute_ignoresUnused Λ D p hLocal hD schedule stop N t s _ _ (live u)
      (hInit u) (hChild u)
    intro i hDiff a child hSch hL
    have hSub := congrFun hProj (e i).1
    have hB := disorderedGWCoins_eq_of_live b n (u (e i).1) (v (e i).1) hSub (e i).2
      (hActive u i a child hSch hL)
    exact hDiff hB
  change Λ (path u).2.test=Λ (path v).2.test
  rw [hStop]

end TFIMCKG
