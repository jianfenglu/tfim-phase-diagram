module
public import TFIMCKG.DisorderedGuardedStageCertificate
/-! Completed abstract stopped-sweep composition: all physical-model
inputs enter only through the explicit safe-site one-step response and
two terminal variation estimates. Neither an abstract population
domination assumption nor a padding-sized variation bill is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V X : Type*} [DecidableEq V]

set_option maxHeartbeats 500000 in
theorem disorderedGuardedStoppedSweep_bill
    (Λ : ((V→X)→ℝ) →ₗ[ℝ] ℂ) (D : V→Finset V) (p : ℝ)
    {b n k : ℕ} (hb : 0<b) (hk : 0<k) (hD : ∀ x,(D x).card≤b)
    (L r r₀ : ℕ) (dist₀ : V→ℕ) (W : Finset V)
    (hLocal : DisorderedGuardedLocalResponse Λ D p (fun x=>dist₀ x+(L+1)≤r/3))
    (hDist : ∀ x y,y∈D x → dist₀ y≤dist₀ x+(L+1))
    (hW : ∀ x,dist₀ x≤r/3→x∈W)
    (hRadius : 12*r₀≤r) (hn : n=r/(4*(L+1)))
    (e : Fin (Fintype.card (DisorderedForestAddress b n k)) ≃ DisorderedForestAddress b n k)
    (hOrder : Monotone (fun i=>disorderedGWAddressDepth b n (e i).2))
    (s : DisorderedRosterState (DisorderedMaterialAddress b n k) V X)
    (hRoot : ∀ a x,s.labels a=some x→a.2.1.val=0 ∧ dist₀ x≤r₀)
    (v c ε t z : ℝ) (hv : 0≤v)
    (hp : 0≤p) (hp1 : p≤1) (ht : 1≤t) (htz : t≤z) (hGate : t*((1-p)+p*z^b)≤z)
    (hε : 0≤ε) (baseline : V→X)
    (hConst : ∀ a : ℝ,Λ (fun _=>a)=0)
    (hSmall : ∀ T (f : (V→X)→ℝ),disorderedSupported T f → (∀ u,|f u|≤1) →
       ‖Λ f‖≤1+Real.exp (v*(T.card:ℝ)))
    (hLarge : ∀ (f : (V→X)→ℝ),disorderedSupported W f → (∀ u,|f u|≤1) →
       ‖Λ f‖≤1+Real.exp (c*(r:ℝ))) :
    ‖Λ s.test‖ ≤
      (k:ℝ)*(p*(b:ℝ))^(n/2)*(1+Real.exp (v*ε*(n:ℝ))) +
      z^k*Real.exp (-(ε*Real.log t)*(n:ℝ)*((n/2:ℕ):ℝ))*(1+Real.exp (c*(r:ℝ))) := by
  obtain ⟨stage,_,hCut,hStage,hFinal⟩ := disorderedConcreteRoster_stageClock hb hk e hOrder
  let N := Fintype.card (DisorderedForestAddress b n k)
  let allowed (x : V) := dist₀ x+(L+1)≤r/3
  let schedule := disorderedActualSchedule b n k e
  let step := disorderedRosterGuardedScanner Λ D p allowed hLocal hD schedule
  let readSize (u : DisorderedRosterState (DisorderedMaterialAddress b n k) V X) :=
    (disorderedMaterialSupport u.labels).card
  let stop := disorderedClockStop stage n ε readSize
  let path (w : DisorderedGWCoinsForest b n k) :=
    disorderedExecuteStop step stop N 0 s (disorderedGWForestScheduledTape b n k e w)
  obtain ⟨F,hF,hAvg⟩ := disorderedGuardedConcreteRoster_forest_average Λ D p allowed hLocal
    b n k hD e stop s (fun a x hx=>(hRoot a x hx).1)
  rw [hAvg]
  apply disorderedStoppingForest_actualSupport_bill b n k p t z ε _ _ hp hp1 ht htz hGate hε
    (by positivity) (by positivity) F
  intro w
  obtain ⟨tape,hTape⟩ := disorderedGWCoinsForestTree_surjective b n k w
  let run := disorderedUnstoppedRun step s (disorderedRosterTapeTotal e tape)
  let S (j : ℕ) := disorderedMaterialSupport (run (stage j)).labels
  let j := disorderedStoppingGeneration n ε (fun l=>(S l).card)
  have hst := disorderedClockStop_at_stage step s (disorderedRosterTapeTotal e tape)
    stage n N ε readSize hStage hFinal
  have hRead : path tape=(stage j,run (stage j)) := by
    change disorderedExecuteStop step stop N 0 s _=_
    have hT : (fun i : Fin N=>disorderedRosterTapeTotal e tape i.val)=
        disorderedGWForestScheduledTape b n k e tape := funext (disorderedRosterTapeTotal_at e tape)
    rw [←hT]
    exact hst
  have hCert (l : ℕ) (hl : l≤n) :
      (S l).card≤disorderedGWForestGeneration b n k l w ∧ S l⊆W := by
    rw [←hTape]
    exact disorderedGuardedConcrete_stage_certified Λ D p hD L r r₀ dist₀ W hLocal hDist hW
      hRadius hn e hOrder stage hCut s hRoot tape l hl
  obtain ⟨hj,hnj,hStop⟩ := disorderedStoppingGeneration_mem n ε (fun l=>(S l).card)
  have hPast (h : ε*(n:ℝ)<((S j).card:ℝ)) :
      ∀ l,(n+1)/2≤l → l≤n → ε*(n:ℝ)<((S l).card:ℝ) := by
    have hjN : j=n := hStop.resolve_left (not_le_of_gt h)
    intro l hlo hhi
    by_contra! hle
    have hMin : j≤l := disorderedStoppingGeneration_first n ε (fun l=>(S l).card)
      l hlo hhi (Or.inl hle)
    have hh : l=j := by omega
    rw [hh] at hle
    exact (not_le_of_gt h) hle
  rw [←hTape,hF]
  change ‖Λ (path tape).2.test‖≤_
  rw [hRead,hTape]
  exact disorderedTerminalVariation_actual Λ baseline W b n k w ε v c (r:ℝ) hv
    j hj hnj S (fun l hl=>(hCert l hl).1) (run (stage j)).test (run (stage j)).normalized
    (run (stage j)).supported hPast (hCert j hnj).2 hConst hSmall hLarge

end TFIMCKG
