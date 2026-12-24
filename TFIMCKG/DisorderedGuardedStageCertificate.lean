module
public import TFIMCKG.DisorderedGuardedRosterForest
public import TFIMCKG.DisorderedRosterStageClock
public import TFIMCKG.DisorderedTerminalVariation
/-! The guarded signed resampling observable is inspected only at the
actual padded breadth-first stage cuts. At these cuts the deduplicated
material support is bounded by the matching Galton--Watson generation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V X : Type*} [DecidableEq V]

def disorderedRosterTapeTotal {b n k : ℕ}
    (e : Fin (Fintype.card (DisorderedForestAddress b n k)) ≃ DisorderedForestAddress b n k)
    (w : DisorderedGWCoinsForest b n k) (t : ℕ) : Bool :=
  if h : t<Fintype.card (DisorderedForestAddress b n k) then
    disorderedGWForestScheduledTape b n k e w ⟨t,h⟩ else false

theorem disorderedRosterTapeTotal_at {b n k : ℕ}
    (e : Fin (Fintype.card (DisorderedForestAddress b n k)) ≃ DisorderedForestAddress b n k)
    (w : DisorderedGWCoinsForest b n k) (i : Fin (Fintype.card (DisorderedForestAddress b n k))) :
    disorderedRosterTapeTotal e w i.val=disorderedGWForestScheduledTape b n k e w i := by
  unfold disorderedRosterTapeTotal
  rw [dite_eq_left i.isLt]

theorem disorderedGuardedConcrete_stage_certified
    (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    {b n k : ℕ} (hD : ∀ x,(D x).card≤b)
    (L r r₀ : ℕ) (dist₀ : V→ℕ) (W : Finset V)
    (hLocal : DisorderedGuardedLocalResponse Λ D p (fun x=>dist₀ x+(L+1)≤r/3))
    (hDist : ∀ x y,y∈D x → dist₀ y≤dist₀ x+(L+1))
    (hW : ∀ x,dist₀ x≤r/3→x∈W)
    (hRadius : 12*r₀≤r) (hn : n=r/(4*(L+1)))
    (e : Fin (Fintype.card (DisorderedForestAddress b n k)) ≃ DisorderedForestAddress b n k)
    (hOrder : Monotone (fun i=>disorderedGWAddressDepth b n (e i).2))
    (stage : ℕ→ℕ) (hCut : ∀ j i,i.val<stage j ↔ disorderedGWAddressDepth b n (e i).2<j)
    (s : DisorderedRosterState (DisorderedMaterialAddress b n k) V X)
    (hRoot : ∀ a x,s.labels a=some x→a.2.1.val=0 ∧ dist₀ x≤r₀)
    (w : DisorderedGWCoinsForest b n k) :
    let schedule := disorderedActualSchedule b n k e
    let next := disorderedRosterGuardedScanner Λ D p (fun x=>dist₀ x+(L+1)≤r/3) hLocal hD schedule
    let run := disorderedUnstoppedRun next s (disorderedRosterTapeTotal e w)
    ∀ j≤n,
      let Γ := disorderedMaterialSupport (run (stage j)).labels
      Γ.card≤disorderedGWForestGeneration b n k j (disorderedGWCoinsForestTree b n k w) ∧ Γ⊆W := by
  intro schedule next run
  let R (a : DisorderedMaterialAddress b n k) (x : V) := dist₀ x≤r₀+a.2.1.val*(L+1)
  let pending := disorderedRosterPending schedule (fun a=>a.2.1.val=0)
  let aux := disorderedRosterScanner (0 : ((V→X)→ℝ) →ₗ[ℝ] ℂ) D p
    (disorderedRoster_local_zero D p) hD schedule
  let qr := disorderedUnstoppedRun aux s (disorderedRosterTapeTotal e w)
  have hInit : disorderedRosterLabelRelation R s.labels := by
    intro a x hx
    exact (hRoot a x hx).2.trans (Nat.le_add_right _ _)
  have hChild (t a ch) (hs : schedule t=some (a,ch)) (x y : V)
      (hx : R a x) (hy : y∈D x) (i : Fin b) : R (ch i) y := by
    obtain ⟨j,_,ha,hch⟩ := disorderedActualSchedule_exists e t a ch hs
    have hd : (ch i).2.1.val=a.2.1.val+1 := by
      rw [ha,hch,disorderedMaterial_child_depth,disorderedMaterial_internal_depth]
    unfold R at *
    rw [hd]
    calc
      _ ≤ dist₀ x+(L+1) := hDist x y hy
      _ ≤ (r₀+a.2.1.val*(L+1))+(L+1) := Nat.add_le_add_right hx _
      _ = _ := by ring
  have hSafe (t a ch x) (hs : schedule t=some (a,ch)) (hx : R a x) :
      dist₀ x+(L+1)≤r/3 := by
    obtain ⟨j,_,ha,_⟩ := disorderedActualSchedule_exists e t a ch hs
    have hd : a.2.1.val<n := by
      rw [ha,disorderedMaterial_internal_depth,←disorderedDecodeAddress_depth]
      exact (disorderedDecodeAddress b n (e j).2).1.isLt
    refine (Nat.add_le_add_right hx _).trans ?_
    calc
      _ = r₀+(a.2.1.val+1)*(L+1) := by ring
      _ ≤ r₀+n*(L+1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hd)) _
      _ ≤ _ := by simpa [hn] using disorderedStoppingRadius_budget r r₀ L hRadius
  have hSim (t : ℕ) : (run t).labels=(qr t).labels ∧ disorderedRosterLabelRelation R (qr t).labels :=
    disorderedGuardedRun_labels_eq Λ 0 D p _ hLocal (disorderedRoster_local_zero D p)
      hD schedule s s (disorderedRosterTapeTotal e w) rfl R hInit hChild hSafe t
  have hWindows : DisorderedRosterWindows schedule pending := disorderedConcreteRosterWindows b n k e hOrder
  have hPending (t : ℕ) : disorderedRosterIsLive (pending t) (qr t).labels := by
    induction t with
    | zero =>
      intro a x hx
      exact (disorderedRosterPending_roots schedule (fun a=>a.2.1.val=0) a).2 (hRoot a x hx).1
    | succ t ih =>
      exact disorderedRosterScanner_pending 0 D p (disorderedRoster_local_zero D p) hD
        schedule pending hWindows t (qr t) ih (disorderedRosterTapeTotal e w t)
  have hLive (t : ℕ) : disorderedRosterIsLive (disorderedMaterialSlotLive w) (qr t).labels := by
    induction t with
    | zero =>
      intro a x hx
      rcases a with ⟨i,j,q⟩
      have hj : j=0 := Fin.ext ((hRoot _ _ hx).1)
      subst j
      cases n <;> rfl
    | succ t ih =>
      apply disorderedRosterScanner_live 0 D p (disorderedRoster_local_zero D p) hD
        schedule t (qr t) (disorderedRosterTapeTotal e w t) (disorderedMaterialSlotLive w) ih
      intro a ch hs hA hCoin j
      obtain ⟨i,hi,ha,hch⟩ := disorderedActualSchedule_exists e t a ch hs
      rw [←hi,disorderedRosterTapeTotal_at] at hCoin
      rw [ha] at hA
      rw [hch]
      exact disorderedMaterial_child_live w (e i) j hA hCoin
  intro j hj
  change (disorderedMaterialSupport (run (stage j)).labels).card≤_ ∧
    disorderedMaterialSupport (run (stage j)).labels⊆W
  rw [(hSim (stage j)).1]
  refine ⟨?_,?_⟩
  · change (disorderedMaterialSupport (qr (stage j)).labels).card≤
      disorderedGWForestGeneration b n k (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (n+1)).val _
    exact disorderedMaterialCard_stageCut e w ⟨j,Nat.lt_succ_of_le hj⟩ (stage j)
      (hCut j) _ (hPending _) (hLive _)
  · intro x hx
    obtain ⟨a,ha⟩ := (disorderedmem_materialSupport _ _).1 hx
    apply hW
    calc
      _ ≤ r₀+a.2.1.val*(L+1) := (hSim (stage j)).2 a x ha
      _ ≤ r₀+n*(L+1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ a.2.1.isLt)) _
      _ ≤ _ := by simpa [hn] using disorderedStoppingRadius_budget r r₀ L hRadius

end TFIMCKG
