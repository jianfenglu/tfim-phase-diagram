module
public import TFIMCKG.OrderedDyadicPhysicalArms
public import TFIMCKG.OrderedSeparatedClusterAlarm

/-! Physical cluster diameter is defined on the *global* color
clusters and only used deterministically. Verification of good
comparison geometry should still use the local bond test. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E X : Type*} [Fintype V] [Fintype E]

def orderedFKClusterSites (s d : E→V) (w : E→Bool)
    (c : Quotient (fkClusterSetoid s d w)) : Set V :=
  {x | Quotient.mk (fkClusterSetoid s d w) x=c}

theorem orderedFKClusterSites_nonempty (s d : E→V) (w : E→Bool)
    (c : Quotient (fkClusterSetoid s d w)) : (orderedFKClusterSites s d w c).Nonempty := by
  induction c using Quotient.inductionOn with
  | _ x => exact ⟨x,rfl⟩

def orderedFKSmallCluster (s d : E→V) (w : E→Bool) (dist : V→V→ℕ) (r : ℕ)
    (c : Quotient (fkClusterSetoid s d w)) : Prop :=
  ∀ u∈orderedFKClusterSites s d w c,∀ v∈orderedFKClusterSites s d w c,dist u v<2*r

theorem orderedFKSmallAlarmInternal (s d : E→V) (w : E→Bool) (dist : V→V→ℕ) (r : ℕ)
    (query : X→V) (block : Bool→Finset X) (region : Set V)
    (hPad : ∀ t,∀ x∈block t,∀ y,dist (query x) y<2*r→y∈region) :
    ∀ c∈orderedSmallAlarmSupport block (fun x=>Quotient.mk (fkClusterSetoid s d w) (query x))
        (orderedFKSmallCluster s d w dist r),orderedFKClusterSites s d w c⊆region := by
  intro c hc
  obtain ⟨t,ht⟩ := hc
  have hsmall : orderedFKSmallCluster s d w dist r c := by
    by_contra h
    exact ht (by simp [orderedSmallFiberWeight,h])
  have hnot : ((block t).filter (fun x=>Quotient.mk (fkClusterSetoid s d w) (query x)=c)).Nonempty := by
    have hweight : (↑((block t).filter
      (fun x=>Quotient.mk (fkClusterSetoid s d w) (query x)=c)).card:ℝ)≠0 := by
      simpa [orderedSmallFiberWeight,hsmall,orderedBlockClusterOccupancy] using ht
    apply Finset.card_pos.mp
    by_contra h
    have hzero : ((block t).filter (fun x=>Quotient.mk (fkClusterSetoid s d w) (query x)=c)).card=0 := by omega
    exact hweight (by simp [hzero])
  obtain ⟨x,hx⟩ := hnot
  obtain ⟨hB,hC⟩ := Finset.mem_filter.mp hx
  intro y hy
  exact hPad t x hB y (hsmall (query x) hC y hy)

theorem orderedFKLargeCluster_shortArm (s d : E→V) (w : E→Bool)
    (dist : V→V→ℕ) (hZero : ∀ x,dist x x=0) (hSym : ∀ x y,dist x y=dist y x)
    (hTri : ∀ x y z,dist x z≤dist x y+dist y z)
    (hNear : ∀ x e,dist x (s e)≤dist x (d e)+1 ∧ dist x (d e)≤dist x (s e)+1)
    (x : V) (r : ℕ) (hr : 0<r)
    (hLarge : ¬orderedFKSmallCluster s d w dist r (Quotient.mk (fkClusterSetoid s d w) x)) :
    orderedFKRadialArm s d (dist x) w x r := by
  have hDia : ∃ u∈orderedFKClusterSites s d w (Quotient.mk (fkClusterSetoid s d w) x),
      ∃ v∈orderedFKClusterSites s d w (Quotient.mk (fkClusterSetoid s d w) x),2*r≤dist u v := by
    unfold orderedFKSmallCluster at hLarge
    push Not at hLarge
    exact hLarge
  obtain ⟨u,hu,v,hv,huv⟩ := hDia
  have hu' : fkIntrinsicConnected s d w x u := (Quotient.exact hu).symm
  have hv' : fkIntrinsicConnected s d w x v := (Quotient.exact hv).symm
  have hFar : r≤dist x u ∨ r≤dist x v := by
    have h := hTri u x v
    rw [hSym u x] at h
    omega
  obtain ⟨y,hy,hxy⟩ : ∃ y,r≤dist x y ∧ fkIntrinsicConnected s d w x y :=
    hFar.elim (fun h=>⟨u,h,hu'⟩) (fun h=>⟨v,h,hv'⟩)
  obtain ⟨z,hz,hxz,_⟩ := orderedFK_firstHit_closed_ball s d (dist x) (hNear x) w r
    (by simpa [hZero] using hr) hy hxy
  exact ⟨z,hz,hxz⟩

theorem orderedFKLongArm_not_small (s d : E→V) (w : E→Bool) (dist : V→V→ℕ)
    (x : V) (r T : ℕ) (hT : 2*r≤T)
    (hArm : orderedFKRadialArm s d (dist x) w x T) :
    ¬orderedFKSmallCluster s d w dist r (Quotient.mk (fkClusterSetoid s d w) x) := by
  intro hs
  obtain ⟨y,hy,hxy⟩ := orderedFKRadialArm_ambient s d (dist x) w hArm
  have hmem : y∈orderedFKClusterSites s d w (Quotient.mk (fkClusterSetoid s d w) x) :=
    Quotient.sound hxy.symm
  have h := hs x rfl y hmem
  omega

end TFIMCKG
