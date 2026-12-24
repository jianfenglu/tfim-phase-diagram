module
public import TFIMCKG.OrderedBlockArmOccupation
public import TFIMCKG.OrderedFKClusterInternal

/-! Retain the actual local bond event: all arm counts and uniqueness
are read from the same masked comparison box. Only the final ES
cluster interpretation uses the global geometry. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E X : Type*} [Fintype V] [Fintype E]

def orderedFKBlockLocalArm (s d : E→V) (dist : V→V→ℕ) (w : E→Bool)
    (R : Set V) (query : X→V) (r : ℕ) (x : X) : Prop :=
  orderedFKRadialArm s d (dist (query x)) (orderedAnnulusRegionMask s d (·∈R) w) (query x) r

theorem orderedFK_mask_mask_of_subset (s d : E→V) (P Q : Set V)
    (hPQ : P⊆Q) (w : E→Bool) :
    orderedAnnulusRegionMask s d (·∈P) (orderedAnnulusRegionMask s d (·∈Q) w) =
      orderedAnnulusRegionMask s d (·∈P) w := by
  funext e
  by_cases h : s e∈P ∧ d e∈P
  · have h' : s e∈Q ∧ d e∈Q := ⟨hPQ h.1,hPQ h.2⟩
    simp [orderedAnnulusRegionMask,h,h']
  · simp [orderedAnnulusRegionMask,h]

theorem orderedFKRegionMask_le (s d : E→V) (P : Set V) (w : E→Bool) :
    orderedAnnulusRegionMask s d (·∈P) w≤w := by
  intro e
  cases h : w e <;> simp [orderedAnnulusRegionMask,h]

theorem orderedFKBlockLong_commonCluster
    (s d : E→V) (dist : V→V→ℕ) (w : E→Bool) (R : Set V) (query : X→V)
    (hSym : ∀ a b,dist a b=dist b a)
    (hTri : ∀ a b c,dist a c≤dist a b+dist b c)
    (hNear : ∀ x e,dist x (s e)≤dist x (d e)+1 ∧ dist x (d e)≤dist x (s e)+1)
    (center : V) (j T : ℕ) (hj : 0<j) (hT : j+j/2≤T)
    (hUn : ¬orderedFKRadialTwoArmFailure s d (dist center)
      (orderedAnnulusRegionMask s d (·∈R) w) j)
    {x y : X} (hx : dist center (query x)≤j/2) (hy : dist center (query y)≤j/2)
    (hLongx : orderedFKBlockLocalArm s d dist w R query T x)
    (hLongy : orderedFKBlockLocalArm s d dist w R query T y) :
    fkIntrinsicConnected s d w (query x) (query y) := by
  let a := orderedAnnulusRegionMask s d (·∈R) w
  have hShort (z : X) (hz : dist center (query z)≤j/2)
      (hL : orderedFKBlockLocalArm s d dist w R query T z) :
      orderedFKRadialArm s d (dist center) a (query z) j := by
    obtain ⟨u,hu,hzu⟩ := orderedFKRadialArm_ambient s d (dist (query z)) a hL
    have hr : j≤dist center u := by
      have hTri' := hTri (query z) center u
      rw [hSym (query z) center] at hTri'
      omega
    obtain ⟨u',hu',hzu',_⟩ := orderedFK_firstHit_closed_ball s d (dist center) (hNear center) a j
      (by omega : dist center (query z)<j) hr hzu
    exact ⟨u',hu',hzu'⟩
  apply fkIntrinsicConnected_mono (orderedFKRegionMask_le s d R w)
  by_contra hn
  exact hUn ⟨query x,query y,hx,hy,hShort x hx hLongx,hShort y hy hLongy,hn⟩

theorem orderedFKBlockGood_occupancy
    (s d : E→V) (dist : V→V→ℕ) (w : E→Bool) (R : Set V) (query : X→V)
    (hZero : ∀ x,dist x x=0) (hSym : ∀ x y,dist x y=dist y x)
    (hTri : ∀ a b c,dist a c≤dist a b+dist b c)
    (hNear : ∀ x e,dist x (s e)≤dist x (d e)+1 ∧ dist x (d e)≤dist x (s e)+1)
    (center : V) (r j T : ℕ) (hr : 0<r) (hj : 0<j) (hT : j+j/2≤T) (hTr : 2*r≤T)
    (blocks : Bool→Finset X) (M : ℝ) (hM : 0<M) (D : ℝ) (hD : 0≤D)
    (hPad : ∀ t,∀ x∈blocks t,∀ y,dist (query x) y<2*r→ y∈R)
    (hCenter : ∀ t,∀ x∈blocks t,dist center (query x)≤j/2)
    (hUn : ¬orderedFKRadialTwoArmFailure s d (dist center)
      (orderedAnnulusRegionMask s d (·∈R) w) j)
    (hShort : ∀ t, M/2≤((blocks t).filter (orderedFKBlockLocalArm s d dist w R query r)).card)
    (hLoss : ∀ t, (((blocks t).filter (fun x=>orderedFKBlockLocalArm s d dist w R query r x ∧
       ¬orderedFKBlockLocalArm s d dist w R query T x)).card:ℝ)≤M/8)
    (hSeam : ∀ t c,orderedFKSmallCluster s d w dist r c →
       orderedBlockClusterOccupancy (blocks t) (fun x=> Quotient.mk (fkClusterSetoid s d w) (query x)) c≤D) :
    let colorAt := fun x=> Quotient.mk (fkClusterSetoid s d w) (query x)
    let small := orderedFKSmallCluster s d w dist r
    (∃ W,¬small W ∧
      (∀ t,3*M/8≤orderedBlockClusterOccupancy (blocks t) colorAt W) ∧
      (∀ t,(∑ c,orderedCompetitorFiberWeight (blocks t) colorAt W small c)≤M/8)) ∧
    (∀ t,(∑ c,(orderedSmallFiberWeight (blocks t) colorAt small c)^2)≤D*((blocks t).card:ℝ)) := by
  let A := orderedFKBlockLocalArm s d dist w R query r
  let B := orderedFKBlockLocalArm s d dist w R query T
  let a := orderedAnnulusRegionMask s d (·∈R) w
  have hSub (x : X) (h : B x) : A x :=
    orderedFKRadialArm_antitone_at s d (dist (query x)) (hNear _) a
      (by simpa [hZero] using hr) (by omega) h
  have hSeed : ∃ z∈blocks false,B z := by
    have hCard := orderedArmCard_long_ge_short_sub_deficit (blocks false) A B
      (fun x _=>hSub x)
    have hCount : 0<((blocks false).filter B).card := by
      have hShort' := hShort false
      have hLoss' := hLoss false
      exact_mod_cast (show 0<(((blocks false).filter B).card:ℝ) by linarith only [hCard,hShort',hLoss',hM])
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hCount
    exact ⟨z,(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩
  obtain ⟨z,hz,hZ⟩ := hSeed
  let W := Quotient.mk (fkClusterSetoid s d w) (query z)
  let C := fun x=> Quotient.mk (fkClusterSetoid s d w) (query x)
  let small := orderedFKSmallCluster s d w dist r
  have hW : ¬small W := by
    apply orderedFKLongArm_not_small s d w dist (query z) r T hTr
    obtain ⟨u,hu,hzu⟩ := hZ
    refine ⟨u,hu,?_⟩
    apply fkIntrinsicConnected_mono _ hzu
    intro e
    by_cases he : dist (query z) (s e)≤T ∧ dist (query z) (d e)≤T
    · simp [orderedAnnulusRegionMask,he]
      exact orderedFKRegionMask_le s d R w e
    · simp [orderedAnnulusRegionMask,he]
  have hLarge (t : Bool) (x : X) (hx : x∈blocks t) (hc : ¬small (C x)) : A x := by
    obtain ⟨q,hq,hxq⟩ := orderedFKLargeCluster_shortArm s d w dist hZero hSym hTri hNear (query x) r hr hc
    have hContain : {v | dist (query x) v≤r} ⊆ R := fun v hv => hPad t x hx v (by
      change dist (query x) v≤r at hv
      omega)
    refine ⟨q,hq,?_⟩
    have he : orderedAnnulusRegionMask s d (fun v=>dist (query x) v≤r)
          (orderedAnnulusRegionMask s d (·∈R) w) =
        orderedAnnulusRegionMask s d (fun v=>dist (query x) v≤r) w := by
      funext e
      by_cases hp : dist (query x) (s e)≤r ∧ dist (query x) (d e)≤r
      · have hR : s e∈R ∧ d e∈R := ⟨hContain hp.1,hContain hp.2⟩
        simp [orderedAnnulusRegionMask,hp,hR]
      · simp [orderedAnnulusRegionMask,hp]
    rw [he]
    exact hxq
  have hLong (t : Bool) (x : X) (hx : x∈blocks t) (hArm : B x) : C x=W :=
    Quotient.sound (orderedFKBlockLong_commonCluster s d dist w R query hSym hTri hNear center j T hj hT
      hUn (hCenter t x hx) (hCenter false z hz) hArm hZ)
  have hOcc (t : Bool) := orderedArmCluster_good_occupancy (blocks t) A B
    (fun x _=>hSub x) C W small hW (hLong t) (hLarge t) M hM.le (hShort t) (hLoss t)
  refine ⟨⟨W,hW,fun t=>(hOcc t).1,fun t=>(hOcc t).2⟩,?_⟩
  intro t
  exact orderedSmallFiberBudget (blocks t) C small D hD (hSeam t)

end TFIMCKG
