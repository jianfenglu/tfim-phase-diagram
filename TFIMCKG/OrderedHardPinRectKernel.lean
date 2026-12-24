module
public import TFIMCKG.OrderedHardPinRectMeshChart
public import TFIMCKG.OrderedWorldlineConstantPinKernel

/-! Exact hard-pin rectangle one-point chart and its physically
normalized continuum comparison. No finite rectangle boundary floor
or continuum equality is assumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators NNReal Topology
set_option maxHeartbeats 650000

theorem orderedHardPinRectMeshMean_eq_fullCollar (n h M : ℕ) (K g : ℝ)
    (x : OrderedRectSite n h) :
    fkPinnedExpectation (graphFKSrc rectPinSrc) (graphFKDst rectPinDst)
      (graphPinColumns M (rectPinBottom n (h+1))) (graphPinColumns M (rectPinPositive n (h+1)))
      (graphFKCoupling M (fun _=>K) g) true
      (fun σ=>spin (σ (orderedPinRectVertices n h (.inl x),0))) =
    orderedLocalGhostMeshMean M orderedRectBondSrc orderedRectBondDst (orderedHardPinRectCollarSite n h)
      (fun _=>K) (fun _=>K) g x 0 := by
  let v := orderedPinRectMeshVertices n h M
  let e := orderedHardPinRectMeshEdges n h M
  let s := orderedHardPinRectMeshSrc n h M
  let d := orderedHardPinRectMeshDst n h M
  let U := orderedRectBondSrc (n:=n) (h:=h)
  let W := orderedRectBondDst (n:=n) (h:=h)
  let H := orderedHardPinRectCollarSite n h
  let J := ghostTrotterStrength (V:=OrderedRectSite n h) (E:=OrderedRectBond n h)
    (H:=OrderedHardPinRectCollar n h) M (fun _=>K) g (fun _=>K)
  let B := orderedHardPinRectDropStrength n h M g
  let G (a : GraphFKVertex (OrderedRectSite n h) M→Bool) := spin (a (x,0))
  let S := orderedRightPinCollapse _ _ ∘ s ∘ Sum.inl
  let D := orderedRightPinCollapse _ _ ∘ d ∘ Sum.inl
  have he : orderedIncidenceIso v e s d (graphFKSrc rectPinSrc) (graphFKDst rectPinDst) := by
    intro i
    exact Or.inl ⟨Equiv.apply_symm_apply v _,Equiv.apply_symm_apply v _⟩
  have hA : fkPinnedExpectation s d ∅ (orderedRightPins _ _) (Sum.elim J B) true
      (fun a=>G (a ∘ Sum.inl)) =
      fkPinnedExpectation (graphFKSrc rectPinSrc) (graphFKDst rectPinDst)
        (graphPinColumns M (rectPinBottom n (h+1))) (graphPinColumns M (rectPinPositive n (h+1)))
        (graphFKCoupling M (fun _=>K) g) true
        (fun σ=>spin (σ (orderedPinRectVertices n h (.inl x),0))) := by
    refine orderedPinnedExpectation_incidenceIso v e s d (graphFKSrc rectPinSrc) (graphFKDst rectPinDst)
      (Sum.elim J B) (graphFKCoupling M (fun _=>K) g)
      ∅ (orderedRightPins _ _) (graphPinColumns M (rectPinBottom n (h+1)))
      (graphPinColumns M (rectPinPositive n (h+1))) he
      (fun i=>(orderedHardPinRectMeshStrength_eq n h M K g i).symm) ?_ _ _ ?_
    · intro a
      simpa only [Finset.notMem_empty,false_or] using (orderedPinRectMeshVertex_pins n h M a).symm
    · intro a
      rfl
  rw [← hA,orderedAllPlusPinOnly_factor_spin s d J B (orderedHardPinRectMeshDrop_pins n h M)]
  have hw (a : GhostTrotterVertex (OrderedRectSite n h) M→Bool) :
      fkSpinWeight S D J a = fkSpinWeight (ghostTrotterSrc U H) (ghostTrotterDst W) J a := by
    apply orderedSpinWeight_incidenceIso (Equiv.refl _) (Equiv.refl _) S D _ _ J J
      (orderedHardPinRectMeshCollapsedIncidence n h M)
      (fun _=>rfl) _ _ (fun _=>rfl)
  unfold orderedLocalGhostMeshMean
  rw [fk_ghostConnection_eq_plusMean]
  let T := GhostTrotterVertex (OrderedRectSite n h) M→Bool
  let L := fkSpinWeight S D J
  let R := fkSpinWeight (ghostTrotterSrc U H) (ghostTrotterDst W) J
  have hsum (i₁ i₂ : Fintype T) (f₁ f₂ : T→ℝ) (hf : ∀ a,f₁ a=f₂ a) :
      (∑ a ∈ @Finset.univ T i₁,f₁ a) = ∑ a ∈ @Finset.univ T i₂,f₂ a := by
    rw [Subsingleton.elim i₁ i₂]
    exact Finset.sum_congr rfl (fun a _=>hf a)
  unfold orderedGhostPinnedSpinAverage
  apply congrArg₂ (·/·)
  · exact hsum _ _
      (fun a=>if a (.inr ()) then G (a ∘ Sum.inl)*L a else 0)
      (fun a=>if a (.inr ()) then spin (a (.inl (x,0)))*R a else 0)
      (fun a=>by
        have h := hw a
        change L a = R a at h
        rw [h]
        rfl)
  · exact hsum _ _
      (fun a=>if a (.inr ()) then L a else 0)
      (fun a=>if a (.inr ()) then R a else 0)
      (fun a=>if_congr Iff.rfl (hw a) rfl)

variable {n h : ℕ}
variable [MeasurableSpace (OrderedRectSite n h)] [MeasurableSingletonClass (OrderedRectSite n h)]

theorem orderedPoisson_fullHardPinRectKernel
    (r : ℝ≥0) (p : OrderedRectSite n h→ℝ≥0) (hp : ∑ x,p x=1) (g : ℝ≥0)
    (hr : ∀ x,r*p x=g) (hg : 0<(g:ℝ)) (K : ℝ) (x : OrderedRectSite n h) :
    orderedWorldlineTiltMean (orderedPoissonWorldlineBridge r p)
      (fun w=>orderedWorldlineSignedEnergy orderedRectBondSrc orderedRectBondDst
        (orderedHardPinRectCollarSite n h) K (orderedPoissonWorldlinePath w) (fun _ _=>true))
      (fun w=>spin (orderedPoissonWorldlinePath w x 0)) =
    rectPinMean n (h+1) K (g:ℝ) (orderedPinRectVertices n h (.inl x)) := by
  apply orderedPoisson_constKernel_rectPin_of_meshChart r p hp g hr hg n (h+1)
    (orderedPinRectVertices n h (.inl x)) orderedRectBondSrc orderedRectBondDst
    (orderedHardPinRectCollarSite n h) K x
  intro M
  simpa only [show spin true=1 by rfl,mul_one] using orderedHardPinRectMeshMean_eq_fullCollar n h M K (g:ℝ) x

end TFIMCKG
