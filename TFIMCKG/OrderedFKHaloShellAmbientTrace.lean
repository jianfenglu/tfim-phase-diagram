module
public import TFIMCKG.OrderedFKHaloGhostMaskedLaw
public import TFIMCKG.OrderedFKAmbientHaloTraceWindow

/-! Register the observable of the actual ordinary pinned shell mark
law on the common ambient code. This is a finite exact result. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology BigOperators
set_option warn.classDefReducibility false
attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

variable {I : Type} [Fintype I]

def orderedHaloCalibrationWordMask (b : OrderedFKHaloTraceIndex I→Bool) : OrderedFKColorTrace I :=
  orderedFKHaloCalibrationMask (fun i j=>b (.inl (i,j)),fun i=>b (.inr i))

theorem orderedHaloShellCode_masked_atom_eq {r : ℕ}
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (Q : Finset ℝ)
    (hQ : ∀ t∈Q,t∈Ico (0:ℝ) 1) (p : I→OrderedContinuumFKPoint)
    (x : I→Site (2*r+1)) (hx : ∀ i,orderedCenteredPhysicalSite r (x i)=(p i).1)
    (t : I→Q) (ht : ∀ i,(t i).val=(p i).2.val)
    (c : OrderedFKColorTrace I) :
    (∫ T,({c}:Set (OrderedFKColorTrace I)).indicator (1 : OrderedFKColorTrace I→ℝ)
      (orderedFKHaloCalibrationMask T) ∂orderedPhysicalWiredTraceLaw
        orderedRectBondSrc orderedRectBondDst (orderedCenteredHaloPinned r (r+1))
        (fun _=>K) (fun _=>hK) g hg Q
        (fun i=>(orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl (x i)),t i))) =
    (orderedFKAmbientWiredShellDyadicLaw r K hK g hg).real
      (orderedFKEventWordSet (orderedFKAmbientHaloTraceFamily r p x)
        (orderedHaloCalibrationWordMask ⁻¹' {c})) := by
  let R := r+1
  let s := @orderedRectBondSrc (2*R) (2*R)
  let d := @orderedRectBondDst (2*R) (2*R)
  let P := orderedCenteredHaloPinned r R
  let J : OrderedRectBond (2*R) (2*R)→ℝ := fun _=>K
  let W := orderedPhysicalFKWiredMarkLaw s d P J (fun _=>hK) g hg
  let X (i : I) : CircleGraphQuery (Site (2*R+1)) Q :=
    (orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl (x i)),t i)
  let E := orderedFKAmbientHaloTraceFamily r p x
  let A := orderedFKEventWordSet E (orderedHaloCalibrationWordMask ⁻¹' ({c}:Set (OrderedFKColorTrace I)))
  let F := fun T=>({c}:Set (OrderedFKColorTrace I)).indicator (1 : OrderedFKColorTrace I→ℝ)
    (orderedFKHaloCalibrationMask T)
  have hA : MeasurableSet A :=
    (orderedFKEventWord_measurable E (orderedFKAmbientHaloTraceFamily_measurable _ _ _))
      ((measurable_of_finite orderedHaloCalibrationWordMask) (measurableSet_singleton c))
  change (∫ T,F T ∂orderedPhysicalWiredTraceLaw s d P J (fun _=>hK) g hg Q X)=
    (W.map (orderedFKAmbientDyadicReadout R)).real A
  have hI : Measurable (A.indicator (1 : OrderedFKAmbientDyadicCode→ℝ)) :=
    measurable_const.indicator hA
  rw [orderedPhysicalWiredTraceLaw_integral s d P J (fun _=>hK) g hg Q hQ X F (measurable_of_finite F),
    ←integral_indicator_one hA,
    integral_map (orderedFKAmbientDyadicReadout_measurable R).aemeasurable
      hI.aestronglyMeasurable]
  apply integral_congr_ae
  let rate := graphPoissonTotalIntensity (V:=Site (2*R+1)) J (fun _=>hK) g hg.le
  let prob := orderedGraphPhysicalTagMass (V:=Site (2*R+1)) J (fun _=>hK) g hg
  have hp := orderedGraphPhysicalTagMass_sum (V:=Site (2*R+1)) J (fun _=>hK) g hg
  have hac : W ≪ markedPoissonCircleLaw rate prob :=
    orderedPhysicalFKWiredMarkLaw_absolutelyContinuous s d P J (fun _=>hK) g hg
  apply Filter.Eventually.filter_mono hac.ae_le
  filter_upwards [markedPoissonCircle_ae_timeSupport rate prob hp Q,
    orderedPoisson_pinnedTrace_eventually s d P rate prob hp Q hQ] with w hw hT
  let C := orderedFKAmbientDyadicReadout R w
  let T := orderedCirclePinnedTrace s d P Q w
  have hCode : orderedFKDyadicRestrict (orderedFKCenteredTag R) C=
      orderedFKDyadicOpenCode id orderedFKTagIsDeath w := by
    funext z
    exact orderedFKAmbientDyadicReadout_registered R w (orderedFKCenteredTag R z.1,z.2) z.1 rfl
  have hMesh : Tendsto orderedFKDyadicMeshSize atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    have h : n<2^n := n.lt_two_pow_self
    unfold orderedFKDyadicMeshSize
    omega
  have hGrid := hMesh.eventually hT
  have hX (i : I) : orderedCenteredPhysicalSite R (X i).1=(p i).1 :=
    (orderedCenteredDLR_innerPhysical _ _).trans (hx i)
  have hHit (i : I) : decide (C∈orderedFKAmbientHaloFixedHit r (x i) (p i).2.val)=T.2 (X i) := by
    have hi : C∈orderedFKAmbientHaloFixedHit r (x i) (p i).2.val ↔ T.2 (X i)=true := by
      change (∀ᶠ n : ℕ in atTop,orderedFKWindowPointColumnDyadic s d P (X i).1 (p i).2.val
        (orderedFKDyadicRestrict (orderedFKCenteredTag R) C) n) ↔ _
      rw [←ht i,hCode]
      have hE : ∀ᶠ n : ℕ in atTop,orderedFKWindowPointColumnDyadic s d P (X i).1 (X i).2.val
          (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) n ↔ T.2 (X i)=true := by
        filter_upwards [hGrid] with n hn
        have hh := congrArg (fun t : OrderedFKColorTrace (CircleGraphQuery (Site (2*R+1)) Q)=>
          t.2 (X i)) hn
        unfold orderedFKWindowPointColumnDyadic
        rw [orderedFKDyadicCodeMeshOpen_physical w (fun j=>(hw j).1)]
        simpa only [orderedMeshPinnedTrace,orderedFKPinnedTrace,decide_eq_true_eq,
          orderedFKWindowPointColumnMesh] using Iff.of_eq (congrArg (·=true) hh)
      exact ⟨fun h=>let ⟨_,he,hh⟩ := (hE.and h).exists; he.mp hh,fun h=>hE.mono fun _ he=>he.mpr h⟩
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hi
  have hPair (i j : I) : decide (C∈orderedFKAmbientInsideConnection R (p i) (p j))=T.1 (X i) (X j) := by
    have hi : C∈orderedFKAmbientInsideConnection R (p i) (p j) ↔ T.1 (X i) (X j)=true := by
      rw [orderedFKAmbientInsideConnection_eq_registered R (p i) (p j) (X i).1 (X j).1 (hX i) (hX j)]
      change orderedFKDyadicCodeEventuallyConnected s d (orderedFKDyadicRestrict (orderedFKCenteredTag R) C)
        (X i).1 (X j).1 (p i).2.val (p j).2.val ↔ _
      rw [←ht i,←ht j,hCode]
      have hE : ∀ᶠ n : ℕ in atTop,
        fkIntrinsicConnected (graphFKSrc s) (graphFKDst d)
          (orderedFKDyadicCodeMeshOpen (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) n)
          ((X i).1,halfOpenCircleCell (orderedFKDyadicMeshSize n) (X i).2.val)
          ((X j).1,halfOpenCircleCell (orderedFKDyadicMeshSize n) (X j).2.val) ↔ T.1 (X i) (X j)=true := by
        filter_upwards [hGrid] with n hn
        have hh := congrArg (fun t : OrderedFKColorTrace (CircleGraphQuery (Site (2*R+1)) Q)=>
          t.1 (X i) (X j)) hn
        rw [orderedFKDyadicCodeMeshOpen_physical w (fun j=>(hw j).1)]
        simpa only [orderedMeshPinnedTrace,orderedFKPinnedTrace,decide_eq_true_eq] using
          Iff.of_eq (congrArg (·=true) hh)
      exact ⟨fun h=>let ⟨_,he,hh⟩ := (hE.and h).exists; he.mp hh,fun h=>hE.mono fun _ he=>he.mpr h⟩
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hi
  have hEq : orderedFKHaloCalibrationMask (fun i j=>T.1 (X i) (X j),fun i=>T.2 (X i))=
      orderedHaloCalibrationWordMask (orderedFKEventWord E C) := by
    apply Prod.ext
    · funext i j
      simp only [orderedFKHaloCalibrationMask,orderedHaloCalibrationWordMask,orderedFKEventWord,E,
        orderedFKAmbientHaloTraceFamily,hHit]
      split
      · rename_i h
        have hPij := hPair i j
        change decide (C∈orderedFKAmbientInsideConnection (r+1) (p i) (p j))=T.1 (X i) (X j) at hPij
        have hNot : C∉orderedFKAmbientHaloFixedHit r (x i) (p i).2.val := by
          intro H
          have hEq := (decide_eq_true H).symm.trans (hHit i)
          exact Bool.noConfusion (hEq.trans h.1)
        simp only [orderedFKAmbientHaloUpperPair,Set.mem_union,Set.mem_inter_iff,hNot,false_and,or_false]
        exact hPij.symm
      · rfl
    · funext i
      exact (hHit i).symm
  change ({c}:Set (OrderedFKColorTrace I)).indicator (1 : OrderedFKColorTrace I→ℝ)
      (orderedFKHaloCalibrationMask (fun i j=>T.1 (X i) (X j),fun i=>T.2 (X i)))=
    A.indicator (1 : OrderedFKAmbientDyadicCode→ℝ) C
  rw [hEq]
  rfl

end TFIMCKG
