module
public import TFIMCKG.OrderedFKRectFaceCorridor
public import TFIMCKG.OrderedFKExposedFaceProfiles
public import TFIMCKG.OrderedFKCorridorUniformRate
public import TFIMCKG.OrderedFKTemporalContactInterval

/-! The literal finite open-rectangle exposed-face conclusion from the
number of regular upper-row contacts. The count is an event on the
actual exposed profile, so fresh completion does not accidentally
condition on unexposed corridor cells. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

private theorem orderedMask_all {V E : Type*} {M : ℕ}
    (w : GraphFKEdge V E M → Bool) : maskedGraphMesh (fun _ => true) w = w := by
  funext a
  cases a <;> simp [maskedGraphMesh]

def orderedRectFaceArm {M n h : ℕ} (U : Finset (Fin (n+1)))
    (T : Finset (OrderedRectSite n h))
    (w : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → Bool) : Prop :=
  ∃ x ∈ U, orderedMeshClearColumn w (orderedRectFaceBottom x) ∧
    ∃ y ∈ T, ∃ v, fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      w (orderedRectFaceBottom x,0) (y,v)

def orderedRectFaceRegular {M n h d : ℕ} (hd : d ≤ h) (U : Finset (Fin (n+1)))
    (T : Finset (OrderedRectSite n h)) (k : ℕ) (hk : 2*k ≤ M)
    (w : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → Bool) : Finset (Fin (n+1)) :=
  U.filter fun x =>
    ¬orderedMeshTemporalDefect (orderedRectFacePoint hd x) (orderedMeshShortPairs M (2*k) hk) w ∧
      ∃ t, ∃ y ∈ T, ∃ v, fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        w (orderedRectFacePoint hd x,t) (y,v)

def orderedRectFaceExposed {M n h : ℕ} (d : ℕ)
    (w : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → Bool) :
    GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → Bool :=
  orderedMeshExpose (orderedMeshExposedCells M (orderedRectFaceOldMask n h d) (orderedRectFaceUpper n h d)) w

/-- Rectangular time-zero arm failure is bounded by the probability of
having too few regular contacts in the exposed upper region, plus
the true fresh-corridor failure. Every fresh corridor and its support
are constructed in the actual open rectangular graph. -/
theorem orderedFKRectFace_noArm_from_regular {M n h d : ℕ}
    (hd : d ≤ h) (hPos : 0 < d) (U : Finset (Fin (n+1))) (T : Finset (OrderedRectSite n h))
    (k : ℕ) (hk : 2*k ≤ M) (m : ℕ)
    (J : OrderedRectBond n h → ℝ) (g K : ℝ)
    (hg : 0 < g) (hK : 0 ≤ K) (hJ : ∀ e, K ≤ J e) :
    let s := @orderedRectBondSrc n h
    let t := @orderedRectBondDst n h
    let H : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → ℝ := graphFKCoupling M J g
    let η := ((k:ℝ)+1)/((M:ℝ)+1)
    let p := Real.exp (-2*g*(d:ℝ)) * (1-Real.exp (-(K*η))) * (1-Real.exp (-K))^(d-1)
    orderedFKEventMass (graphFKSrc s) (graphFKDst t) H (fun w => ¬orderedRectFaceArm U T w) ≤
      orderedFKEventMass (graphFKSrc s) (graphFKDst t) H
        (fun w => (orderedRectFaceRegular hd U T k hk (orderedRectFaceExposed d w)).card < m) +
      (1-p)^m * fkFreePartition (graphFKSrc s) (graphFKDst t) H := by
  classical
  dsimp only
  let η := ((k:ℝ)+1)/((M:ℝ)+1)
  let p := Real.exp (-2*g*(d:ℝ)) * (1-Real.exp (-(K*η))) * (1-Real.exp (-K))^(d-1)
  let X := OrderedRectSite n h
  let E := OrderedRectBond n h
  let D₀ := GraphFKEdge X E M
  have hKη : 0 ≤ K*η := mul_nonneg hK (by dsimp [η]; positivity)
  have ha : 0 ≤ 1-Real.exp (-(K*η)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hKη))
  have hb : 0 ≤ 1-Real.exp (-K) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK))
  have hp : 0 ≤ p := mul_nonneg (mul_nonneg (Real.exp_pos _).le ha) (pow_nonneg hb _)
  have hp' : p ≤ 1 := by
    dsimp [p]
    have hA : Real.exp (-2*g*(d:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have hn : 0 ≤ 2*g*(d:ℝ) := by positivity
      linarith)
    have hB : 1-Real.exp (-(K*η)) ≤ 1 := by linarith [Real.exp_pos (-(K*η))]
    have hC : 1-Real.exp (-K) ≤ 1 := by linarith [Real.exp_pos (-K)]
    have hAB : Real.exp (-2*g*(d:ℝ)) * (1-Real.exp (-(K*η))) ≤ 1 := by
      simpa only [mul_one] using mul_le_mul hA hB ha zero_le_one
    simpa only [one_mul] using mul_le_mul hAB (pow_le_one₀ hb hC (n := d-1)) (pow_nonneg hb _) zero_le_one
  let profile : (D₀ → Bool) → (D₀ → Bool) := orderedRectFaceExposed d
  let good : (D₀ → Bool) → Prop := fun f => m ≤ (orderedRectFaceRegular hd U T k hk f).card
  let arm := orderedRectFaceArm (M := M) U T
  let H : D₀ → ℝ := graphFKCoupling M J g
  have hMain := @orderedFKMeshExposedFace_profile_noArm_le X E (D₀ → Bool) (Fin (n+1)) _ _ M _
    orderedRectBondSrc orderedRectBondDst J g (fun e => hK.trans (hJ e)) hg
    profile good arm m p hp hp' (by
      intro w0 hw0
      let D := orderedRectFaceRegular hd U T k hk w0
      let S (x : Fin (n+1)) := orderedRectFaceFreshSites hd x
      let F (x : Fin (n+1)) := orderedRectFaceFreshBonds hd x
      let entry (x : Fin (n+1)) := orderedRectFaceEntry hd hPos x
      have hGrid (x) (hx : x ∈ D) : ∃ y : GraphFKVertex X M, ∃ A : Finset (Fin (M+1)),
          y.1 ∈ T ∧ A.card = k+1 ∧
          ∀ t ∈ A, fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
            w0 (orderedRectFacePoint hd x,t) y := by
        obtain ⟨_,hGood,t,y,hy,v,hc⟩ := Finset.mem_filter.mp hx
        have hc' : fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
            (maskedGraphMesh (fun _ => true) w0) (orderedRectFacePoint hd x,t) (y,v) := by
          simpa only [orderedMask_all] using hc
        obtain ⟨A,hA,hA'⟩ := orderedMeshTemporalContact_interval hk orderedRectBondSrc orderedRectBondDst
          (fun _ => true) (orderedRectFacePoint hd x) w0 t (y,v) hGood hc'
        rw [orderedMask_all] at hA'
        exact ⟨(y,v),A,hy,hA,hA'⟩
      choose y W hy hW hContact using hGrid
      let I (x : Fin (n+1)) (e : E) : Finset (Fin (M+1)) :=
        if hx : x ∈ D then (if e = entry x then W x hx else Finset.univ) else Finset.univ
      have hI (x) (hx : x ∈ D) : I x (entry x) = W x hx := by simp [I,hx]
      refine ⟨D,S,F,I,hw0,?_,?_,?_,?_⟩
      · intro x _ e he
        exact orderedMeshExpose_eventSupport _ _ e
          ((Finset.disjoint_left.mp (orderedRectFaceCorridor_fresh hd x (I x))) he)
      · intro x _ z _ hxz
        exact orderedRectFaceCorridor_disjoint hd hxz _ _
      · intro x hx
        apply orderedMeshCorridorRate_ge_contact (S x) (F x) (entry x) (orderedRectFaceEntry_mem hd hPos x)
          (I x) J g K η hg.le hK (by dsimp [η]; positivity)
          (orderedRectFaceFreshSites_card hd x).le (orderedRectFaceFreshBonds_card hd x).le
        · rw [hI x hx,hW x hx,Nat.cast_add,Nat.cast_one]
        · intro e _ he
          simp [I,hx,he]
        · intro e _
          exact hJ e
      · intro x hx w hw hSuccess
        have hw' : orderedRectFaceExposed d w = w0 := hw
        have hContact' (t) (ht : t ∈ I x (entry x)) :
            fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
              w (orderedRectFacePoint hd x,t) (y x hx) := by
          rw [hI x hx] at ht
          have hc := hContact x hx t ht
          rw [← hw'] at hc
          exact fkIntrinsicConnected_mono (orderedMeshExpose_le _ _) hc
        obtain ⟨hClear,hFinish⟩ := orderedRectFaceCorridor_complete hd hPos x (I x) w (y x hx)
          hContact' hSuccess
        exact ⟨x,Finset.filter_subset _ _ hx,hClear,(y x hx).1,hy x hx,(y x hx).2,hFinish⟩)
  have hBad : (fun w => ¬good (profile w)) =
      (fun w => (orderedRectFaceRegular hd U T k hk (orderedRectFaceExposed d w)).card < m) := by
    funext w
    exact propext (Nat.not_le)
  rw [hBad] at hMain
  exact hMain

end TFIMCKG
