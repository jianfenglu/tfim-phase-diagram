module
public import TFIMCKG.OrderedRationalPositiveWallComparison
public import TFIMCKG.OrderedNativeFromOrdinaryPhaseFlip
public import TFIMCKG.OrderedFiniteWorldlineBoundedComparison
public import TFIMCKG.OrderedFiniteWorldlineActionMeasurable

/-! Positive marked cylinder comparison inside an arbitrary-offset
square, keeping the actual all-plus wall on the outer boundary. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology BigOperators NNReal Interval

abbrev OrderedDisplacedSplitSite (r R dx dy : ℕ) :=
  Site (2*r+1) ⊕ OrderedRectOuter (orderedDisplacedDLRCore r R dx dy)

set_option maxHeartbeats 350000 in
theorem orderedDisplacedAllTrue_outer_le_inner
    {r R dx dy : ℕ} (fit : OrderedDisplacedSquareFit r R dx dy)
    [MeasurableSingletonClass (OrderedDisplacedSplitSite r R dx dy)]
    {I : Type} [Fintype I] (x : I→Site (2*r+1)) (q : I→OrderedWorldlineRationalTime)
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K) :
    (∫ w,orderedPhysicalAllTrue (orderedPoissonWorldlinePath w)
        (fun i=>orderedDisplacedDLRVertexEquiv fit (.inl (x i))) q
      ∂orderedAmbientMarkedGibbs R (.pin true) g K) ≤
    ∫ w,orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x q
      ∂orderedAmbientMarkedGibbs r (.pin true) g K := by
  let A := Site (2*r+1)
  let B := OrderedRectOuter (orderedDisplacedDLRCore r R dx dy)
  let s := orderedRectBondSrc (n:=2*r) (h:=2*r)
  let d := orderedRectBondDst (n:=2*r) (h:=2*r)
  let u := orderedRectOuterSrc (P:=orderedDisplacedDLRCore r R dx dy)
  let v := orderedRectOuterDst (P:=orderedDisplacedDLRCore r R dx dy)
  let c := criticalExitInner r
  let f := orderedDisplacedDLRExit fit
  let ell := orderedDisplacedDLRWallAnchor (.pin true) fit
  let S := orderedPhysicalSplitSrc s u c
  let D := orderedPhysicalSplitDst d v f
  let ev := orderedDisplacedDLRVertexEquiv fit
  let ee := orderedDisplacedDLREdgeEquiv fit
  let b : CriticalSquareExit R→ℝ→Bool := fun _ _=>true
  let WB := OrderedPoissonWorldlineSample B
  let WA := OrderedPoissonWorldlineSample A
  let _ : Nonempty B := ⟨f (0,0)⟩
  let ν := orderedUniformPoissonWorldline A g
  let η := orderedUniformPoissonWorldline B g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g)
  let _ : IsProbabilityMeasure η := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum B) g (orderedUniformPoissonRate_tag B g)
  let G := orderedNormalizedGibbsWeight (orderedUniformPoissonWorldline (A⊕B) g)
    (fun w=>orderedWorldlineSignedEnergy S D (Sum.inr∘ell) K (orderedPoissonWorldlinePath w) b)
  let W := fun p : WA×WB => Real.exp (orderedWorldlineSignedEnergy s d c K
    (orderedPoissonWorldlinePath p.1) (fun e=>orderedPoissonWorldlinePath p.2 (f e)))
  let O := fun w : WB => Real.exp (orderedPhysicalExteriorAction u v ell K (orderedPoissonWorldlinePath w) b)
  let J := orderedFiniteWorldlineJointLaw ν η W O
  let RX := fun w : OrderedPoissonWorldlineSample (A⊕B) => orderedWorldlineRationalRead (orderedPoissonWorldlinePath w)
  let RY := fun w : WA×WB => orderedWorldlineRationalRead (orderedWorldlineSeparatedPath w)
  have hRx : Measurable RX := Measurable.of_eval (fun z=>orderedPoissonWorldlinePath_measurable z.1 _)
  have hRy : Measurable RY := by
    apply Measurable.of_eval
    rintro ⟨a|a,t⟩
    · exact (orderedPoissonWorldlinePath_measurable a (t.1:ℝ)).comp measurable_fst
    · exact (orderedPoissonWorldlinePath_measurable a (t.1:ℝ)).comp measurable_snd
  have hOut (i : CriticalSquareExit R) : ev ((Sum.inr∘ell) i)=criticalExitInner R i := rfl
  have hRe : G.map (orderedWorldlineSampleRelabel ev)=orderedAmbientMarkedGibbs R (.pin true) g K :=
    orderedPhysicalGibbsLaw_relabel ev ee S D orderedRectBondSrc orderedRectBondDst
      (orderedDisplacedDLR_incidence fit) (Sum.inr∘ell) (criticalExitInner R) hOut K g b
      (fun _=>orderedFiniteJump_const _)
  have hProduct : G.map RX=J.map RY :=
    orderedPhysicalFiniteGibbsLaw_rationalProduct g K s d u v c f ell b
      (fun _=>orderedFiniteJump_const _)
  let L := fun X : OrderedRationalRodArray (A⊕B) =>
    if ∀ i,X (.inl (x i),q i)=true then (1:ℝ) else 0
  let H := fun w : OrderedPoissonWorldlineSample (Site (2*R+1)) =>
    orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) (fun i=>ev (.inl (x i))) q
  let F := fun w : WA => orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x q
  have hL : Measurable L := by
    apply (measurable_of_countable (fun a : I→Bool=>if ∀ i,a i=true then (1:ℝ) else 0)).comp
    exact Measurable.of_eval (fun i=>measurable_pi_apply ((Sum.inl (x i) : A⊕B),q i))
  have hH : Measurable H := by
    apply (measurable_of_countable (fun a : I→Bool=>if ∀ i,a i=true then (1:ℝ) else 0)).comp
    exact Measurable.of_eval (fun i=>orderedPoissonWorldlinePath_measurable (ev (.inl (x i))) ((q i).1:ℝ))
  have hF : Measurable F := by
    apply (measurable_of_countable (fun a : I→Bool=>if ∀ i,a i=true then (1:ℝ) else 0)).comp
    exact Measurable.of_eval (fun i=>orderedPoissonWorldlinePath_measurable (x i) ((q i).1:ℝ))
  have hHR : H∘orderedWorldlineSampleRelabel ev=L∘RX := by
    funext w
    simp [H,L,RX,orderedPhysicalAllTrue,orderedWorldlineRationalRead,orderedWorldlineRelabel_path] <;> rfl
  have hLF : L∘RY=F∘Prod.fst := rfl
  have hOuter : (∫ w,H w ∂orderedAmbientMarkedGibbs R (.pin true) g K)=(∫ p,F p.1 ∂J) := by
    calc
      _ = ∫ w,(H∘orderedWorldlineSampleRelabel ev) w ∂G := by
        rw [←hRe]
        exact integral_map (orderedWorldlineSampleRelabel_measurable ev).aemeasurable hH.aestronglyMeasurable
      _ = ∫ X,L X ∂G.map RX := by
        rw [hHR]
        exact (integral_map hRx.aemeasurable hL.aestronglyMeasurable).symm
      _ = ∫ X,L X ∂J.map RY := by rw [hProduct]
      _ = _ := by
        rw [integral_map hRy.aemeasurable hL.aestronglyMeasurable]
        change (∫w,(L∘RY) w ∂J)=_
        rw [hLF]
        rfl
  let _ : IsProbabilityMeasure (G.map (orderedWorldlineSampleRelabel ev)) := by
    rw [hRe]
    exact orderedAmbientMarkedGibbs_isProbability R (.pin true) g K
  let _ : IsProbabilityMeasure G := Measure.isProbabilityMeasure_of_map
    (f:=orderedWorldlineSampleRelabel ev) (orderedWorldlineSampleRelabel_measurable ev).aemeasurable
  let _ : IsProbabilityMeasure (J.map RY) := hProduct ▸ (inferInstance : IsProbabilityMeasure (G.map RX))
  let _ : IsProbabilityMeasure J := Measure.isProbabilityMeasure_of_map hRy.aemeasurable
  have hW : Measurable W := orderedPoissonPhysicalInsideWeight_measurable s d c f K
  have hO : Measurable O := orderedPoissonPhysicalOutsideWeight_measurable u v ell K b
    (fun _=>orderedFiniteJump_const _)
  let CW := |K| * ((Fintype.card (OrderedRectBond (2*r) (2*r)):ℝ)+(Fintype.card (CriticalSquareExit r):ℝ))
  let CO := |K| * ((Fintype.card (OrderedRectOutsideBond (orderedDisplacedDLRCore r R dx dy)):ℝ)+
    (Fintype.card (CriticalSquareExit R):ℝ))
  have hWB (p : WA×WB) : Real.exp (-CW)≤W p ∧ W p≤Real.exp CW := by
    have hb := abs_le.mp (orderedSignedEnergy_abs_bound s d c K (orderedPoissonWorldlinePath p.1)
      (fun i=>orderedPoissonWorldlinePath p.2 (f i)))
    exact ⟨Real.exp_le_exp.mpr hb.1,Real.exp_le_exp.mpr hb.2⟩
  have hOB (p : WB) : Real.exp (-CO)≤O p ∧ O p≤Real.exp CO := by
    have hb := abs_le.mp (orderedSignedEnergy_abs_bound u v ell K (orderedPoissonWorldlinePath p) b)
    exact ⟨Real.exp_le_exp.mpr hb.1,Real.exp_le_exp.mpr hb.2⟩
  have hFb (w : WA) : |F w|≤1 := by unfold F orderedPhysicalAllTrue; split_ifs <;> norm_num
  let E := fun w : WA=>orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath w) (fun _ _=>true)
  let C := orderedWorldlineTiltMean ν E F
  have hC (w : WB) : orderedFiniteWorldlineInteriorMean ν W F w≤C :=
    orderedPoisson_allTrue_wall_domination g hg K hK s d c (fun e=>orderedPoissonWorldlinePath w (f e))
      (fun i=>orderedPoissonWorldline_spin_finiteJump w (f i)) x q
  have hEF : Measurable E := (Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d c K
    (fun _ _=>true) (fun _=>orderedFiniteJump_const _))).measEnergy
  have hInner : (∫w,F w ∂orderedAmbientMarkedGibbs r (.pin true) g K)=C := by
    change (∫w,F w ∂orderedNormalizedGibbsWeight ν E)=_
    exact orderedNormalizedGibbs_integral_eq_tiltMean ν E F hEF _
      (fun w=>orderedSignedEnergy_abs_bound s d c K (orderedPoissonWorldlinePath w) (fun _ _=>true))
  change (∫w,H w ∂orderedAmbientMarkedGibbs R (.pin true) g K)≤
    (∫w,F w ∂orderedAmbientMarkedGibbs r (.pin true) g K)
  rw [hOuter,hInner]
  have hf0 (w : WA) : 0≤F w := by unfold F orderedPhysicalAllTrue; split_ifs <;> norm_num
  exact orderedFiniteWorldlineBoundedInterior_le ν η W O F hW hO hF
    (Real.exp (-CW)) (Real.exp CW) (Real.exp (-CO)) (Real.exp CO) C
    (Real.exp_pos _) (Real.exp_pos _) hWB hOB hFb hf0 hC

end TFIMCKG
