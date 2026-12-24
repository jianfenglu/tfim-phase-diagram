module
public import TFIMCKG.OrderedWiredAllTrueFinite
public import TFIMCKG.OrderedFiniteFKTraceRegistration
public import TFIMCKG.OrderedWorldlineConstantGhostKernel
public import TFIMCKG.OrderedSparseRawPartition

/-! Actual finite constant-plus Gibbs marks are matched to the
literal pinned FK continuum law, using the existing harmless dummy
ghost column convention. The entire ghost column is pinned, and
all its hit clusters have deterministic plus colour. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology NNReal

variable {V E H I : Type} [Fintype V] [Fintype E] [Fintype H] [Fintype I]

private theorem orderedWired_sum_pin_subtype {X : Type*} [Fintype X] (P : X→Prop) (F : X→ℝ) :
    (∑ x : X,if P x then F x else 0) = ∑ x : {x // P x},F x.1 := by
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter P) (fun x=>by simp) F

theorem orderedGhostPinnedSpinWord_mesh_scalar (M : ℕ) (s d : E→V) (h : H→V)
    (J : E→ℝ) (B : H→ℝ) (g : ℝ) (F : (GraphFKVertex V M→Bool)→ℝ) :
    (∑ σ : GraphFKVertex (V⊕Unit) M→Bool,
      if fkPins (graphPinColumns M ∅) (graphPinColumns M (extraGraphGhostSet V)) true σ
      then F (fun z=>σ (.inl z.1,z.2))*fkSpinWeight (graphFKSrc (ghostFieldGraphSrc s h))
        (graphFKDst (ghostFieldGraphDst d)) (graphFKCoupling M (Sum.elim J B) g) σ else 0) =
      Real.exp (((M:ℝ)+1)*trotterTemporalIsing (g/((M:ℝ)+1))) *
        (∑ σ : GhostTrotterVertex V M→Bool,if σ (.inr ()) then
          F (σ∘Sum.inl)*fkSpinWeight (ghostTrotterSrc s h) (ghostTrotterDst d)
            (ghostTrotterStrength M J g B) σ else 0) := by
  let e := permanentGhostPlusEquiv V M
  let C := Real.exp (((M:ℝ)+1)*trotterTemporalIsing (g/((M:ℝ)+1)))
  let A (σ : GhostTrotterVertex V M→Bool) :=
    F (σ∘Sum.inl)*fkSpinWeight (ghostTrotterSrc s h) (ghostTrotterDst d) (ghostTrotterStrength M J g B) σ
  let T (σ : GraphFKVertex (V⊕Unit) M→Bool) :=
    F (fun z=>σ (.inl z.1,z.2))*fkSpinWeight (graphFKSrc (ghostFieldGraphSrc s h))
      (graphFKDst (ghostFieldGraphDst d)) (graphFKCoupling M (Sum.elim J B) g) σ
  let S (σ : GhostTrotterVertex V M→Bool) := σ (.inr ())=true
  change (∑ σ,if fkPins _ _ true σ then T σ else 0)=C*∑ σ,if S σ then A σ else 0
  have hR : (∑ σ,if S σ then A σ else 0) = ∑ σ : permanentGhostPlus V M,A σ.val := by
    convert orderedWired_sum_pin_subtype S A using 1
    · apply Finset.sum_congr (by ext; simp)
      intro σ _
      by_cases hh : S σ <;> simp_all [S]
    · exact Finset.sum_congr (by ext; simp) (fun _ _=>rfl)
  rw [orderedWired_sum_pin_subtype,hR,Finset.mul_sum]
  symm
  have hf (σ : permanentGhostPlus V M) :
      C*A σ.1=T (e σ).1 := by
    dsimp only [T,A]
    change _ = _ * fkSpinWeight _ _ _ (liftGhostTimeConfig σ.1)
    rw [ghost_pinnedMesh_extra_scalar M s d h J B g σ.1]
    have he : (fun z : GraphFKVertex V M=>(e σ).1 (.inl z.1,z.2))=σ.1∘Sum.inl := by
      funext z
      rcases z with ⟨x,j⟩
      rfl
    rw [he]
    ring
  convert Fintype.sum_equiv e (fun a=>C*A a.1) (fun b=>T b.1) hf using 1
  all_goals exact Finset.sum_congr (by ext; simp) (fun _ _=>rfl)

set_option maxHeartbeats 1200000 in
theorem orderedGhostPinnedPlus_mesh_eq_trace
    (M : ℕ) (s d : E→V) (h : H→V) (K g : ℝ)
    (x : I→V) (j : I→Fin (M+1)) :
    orderedGhostPinnedSpinAverage (ghostTrotterSrc s h) (ghostTrotterDst d)
      (ghostTrotterStrength M (fun _=>K) g (fun _=>K)) (.inr ())
      (fun σ=>if ∀ i,σ (.inl (x i,j i))=true then 1 else 0) =
    meshCountTiltedMean M (graphMeshTrotterOpen M (fun _ : E⊕H=>K) g)
      (graphMeshUnpinnedClusters M (ghostFieldGraphSrc s h) (ghostFieldGraphDst d)
        ({Sum.inr ()}:Set (V⊕Unit)))
      (fun a=>orderedFKColorTrace_allTrue (Measure.dirac true)
        (orderedFKPinnedTrace (graphFKSrc (ghostFieldGraphSrc s h)) (graphFKDst (ghostFieldGraphDst d)) a
          (Prod.fst ⁻¹' ({Sum.inr ()}:Set (V⊕Unit))) (fun i=>(.inl (x i),j i)))) := by
  let s' := graphFKSrc (M:=M) (ghostFieldGraphSrc s h)
  let d' := graphFKDst (M:=M) (ghostFieldGraphDst (H:=H) d)
  let J := graphFKCoupling (V:=V⊕Unit) M (fun _ : E⊕H=>K) g
  let P := graphPinColumns M (extraGraphGhostSet V)
  let x' (i : I) : GraphFKVertex (V⊕Unit) M := (Sum.inl (x i),j i)
  let F (σ : GraphFKVertex V M→Bool) := if ∀ i,σ (x i,j i)=true then (1:ℝ) else 0
  let C := Real.exp (((M:ℝ)+1)*trotterTemporalIsing (g/((M:ℝ)+1)))
  let T := (fun z : E⊕H=>K)
  have hT : Sum.elim (fun _ : E=>K) (fun _ : H=>K)=T := by funext z; cases z <;> rfl
  have hN := orderedGhostPinnedSpinWord_mesh_scalar M s d h (fun _=>K) (fun _=>K) g F
  have hD := orderedGhostSpinPartition_mesh_scalar M s d h (fun _=>K) (fun _=>K) g
  rw [hT] at hN hD
  have hPins (σ : GraphFKVertex (V⊕Unit) M→Bool) :
      fkPins (graphPinColumns M ∅) (graphPinColumns M (extraGraphGhostSet V)) true σ ↔
        (∀ y∈P,σ y=true) := by
    simp [fkPins,graphPinColumns,P]
  have hSet : (P:Set (GraphFKVertex (V⊕Unit) M))=
      Prod.fst ⁻¹' ({Sum.inr ()}:Set (V⊕Unit)) := by
    ext z
    rcases z with ⟨z,t⟩
    simp [P,graphPinColumns,extraGraphGhostSet,eq_comm]
  have hColor := orderedFKPinned_plusSpinWord_eq_trace s' d' J P x'
  have hB (a : GraphFKEdge (V⊕Unit) (E⊕H) M→Bool) :
      fkBondWeight J a=bernoulliProductMass (graphMeshTrotterOpen M T g) a := by
    unfold bernoulliProductMass fkBondWeight
    apply Finset.prod_congr rfl
    intro e _
    cases a e <;> simp [J,T,graphMeshTrotterOpen,bernoulliBitMass]
  rw [hSet] at hColor
  simp_rw [hB] at hColor
  have hD' := hD
  unfold fkPinnedSpinPartition orderedGhostSpinPartition at hD'
  simp_rw [hPins] at hN hD'
  have he := congrArg₂ (·/·) hN hD'
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne'] at he
  refine Eq.trans ?_ (he.symm.trans (Eq.trans ?_ (hColor.trans ?_)))
  · unfold orderedGhostPinnedSpinAverage
    apply congrArg₂ (·/·) <;> apply Finset.sum_congr (by ext; simp) <;> intro σ _ <;>
      cases hσ : σ (.inr ()) <;> simp [F,Function.comp_apply]
  · apply congrArg₂ (·/·) <;> apply Finset.sum_congr (by ext; simp) <;> intro σ _
    · by_cases hσ : ∀ z∈P,σ z=true
      · simp only [ite_eq_left hσ]
        congr 1
      · simp only [ite_eq_right hσ]
    · split_ifs <;> rfl
  · unfold meshCountTiltedMean
    apply congrArg₂ (·/·) <;> apply Finset.sum_congr (by ext; simp) <;> intro a _ <;>
      rfl

variable [DecidableEq V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
variable [MeasurableSpace ((E⊕H)⊕(V⊕Unit))] [MeasurableSingletonClass ((E⊕H)⊕(V⊕Unit))]

def orderedPlusPhysicalMarkedGibbs (s d : E→V) (h : H→V) (g : ℝ≥0) (K : ℝ) :
    Measure (OrderedPoissonWorldlineSample V) :=
  orderedNormalizedGibbsWeight (orderedUniformPoissonWorldline V g)
    (fun w=>orderedWorldlineSignedEnergy s d h K (orderedPoissonWorldlinePath w) (fun _ _=>true))

omit [MeasurableSpace ((E⊕H)⊕(V⊕Unit))] [MeasurableSingletonClass ((E⊕H)⊕(V⊕Unit))] in
theorem orderedPlusMesh_allTrue_tendsto
    (s d : E→V) (h : H→V) (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ)
    (x : I→V) (q : I→OrderedWorldlineRationalTime) (M : ℕ→ℕ)
    (j : (n : ℕ)→I→Fin (M n+1)) (hM : Tendsto M atTop atTop)
    (hq : ∀ n i,orderedWorldlineStepTime (M n) (j n i)=((q i).1:ℝ)) :
    Tendsto (fun n=>orderedGhostPinnedSpinAverage (ghostTrotterSrc s h) (ghostTrotterDst d)
      (ghostTrotterStrength (M n) (fun _=>K) (g:ℝ) (fun _=>K)) (.inr ())
      (fun a=>if ∀ i,a (.inl (x i,j n i))=true then (1:ℝ) else 0)) atTop
      (𝓝 (∫w,orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x q
        ∂orderedPlusPhysicalMarkedGibbs s d h g K)) := by
  let ν := orderedUniformPoissonWorldline V g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum V) g (orderedUniformPoissonRate_tag V g)
  let ext := fun (_ : H) (_ : ℝ)=>true
  let F := fun w : OrderedPoissonWorldlineSample V=>orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x q
  let FM := fun n (a : SpinConfig (GraphFKVertex V (M n)))=>if ∀ i,a (x i,j n i)=true then (1:ℝ) else 0
  have hF : Measurable F := by
    apply (measurable_of_countable (fun a : I→Bool=>if ∀ i,a i=true then (1:ℝ) else 0)).comp
    exact Measurable.of_eval (fun i=>orderedPoissonWorldlinePath_measurable (x i) ((q i).1:ℝ))
  have hFbm (n : ℕ) (w : OrderedPoissonWorldlineSample V) :
      FM n (orderedWorldlineRead orderedPoissonWorldlinePath (M n) w)=F w := by
    simp [FM,F,orderedPhysicalAllTrue,orderedWorldlineRead,hq]
  have hFb : ∀ᵐ w ∂ν,|F w|≤1 := ae_of_all _ (fun w=>by
    unfold F orderedPhysicalAllTrue
    split_ifs <;> norm_num)
  let E := fun w=>orderedWorldlineSignedEnergy s d h K (orderedPoissonWorldlinePath w) ext
  let EM (n : ℕ) (w : OrderedPoissonWorldlineSample V) :=
    orderedWorldlineSignedMeshEnergy (M n) s d h K ext
      (orderedWorldlineRead orderedPoissonWorldlinePath (M n) w)
  let R := Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d h K ext
    (fun _=>orderedFiniteJump_const (spin true)))
  have ht : Tendsto (fun n=>orderedWorldlineTiltMean ν (EM n) F) atTop
      (𝓝 (orderedWorldlineTiltMean ν E F)) := by
    apply orderedWorldlineTiltMean_tendsto ν EM (fun _=>F) E F R.C 1 (by norm_num)
      (fun n=>R.measMesh (M n)) (fun _=>hF) R.measEnergy hF
      (fun n=>R.boundMesh (M n)) (fun _=>hFb) R.boundEnergy
    · filter_upwards [R.limitEnergy] with w hw
      exact hw.comp hM
    · exact ae_of_all _ (fun _=>tendsto_const_nhds)
  have hL : (∫w,F w ∂orderedPlusPhysicalMarkedGibbs s d h g K)=orderedWorldlineTiltMean ν E F :=
    orderedNormalizedGibbs_integral_eq_tiltMean ν E F R.measEnergy _
      (fun w=>orderedSignedEnergy_abs_bound s d h K (orderedPoissonWorldlinePath w) ext)
  change Tendsto _ atTop (𝓝 (∫w,F w ∂orderedPlusPhysicalMarkedGibbs s d h g K))
  rw [hL]
  apply ht.congr
  intro n
  let U := orderedWorldlineUnweightedMeshRegistration_actualPoisson s d
    (orderedUniformPoissonRate V g) (orderedUniformPoissonTag V) (orderedUniformPoissonTag_sum V)
    g (orderedUniformPoissonRate_tag V g) hg
  have hreg := orderedWorldlineSignedMeshRegistration_of_unweighted ν orderedPoissonWorldlinePath s d h K
    (g:ℝ) ext U (M n) (FM n)
  simp_rw [hFbm] at hreg
  rw [←hreg]
  have hm := orderedWorldlineConstMeshMean_eq_ghost (M n) s d h K (g:ℝ) true (FM n)
  simpa only [show spin true=1 from rfl,mul_one,FM,Function.comp_apply] using hm

/-- Native finite constant-plus physical marked law, checked at any
finite rational word, using the actual plus-pinned Poisson weight.
The flag is a path to the entire ghost column, not one fixed ghost time. -/
theorem orderedPlusPhysical_allTrue_eq_markedWiredTrace
    (s d : E→V) (h : H→V) (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (r : ℝ≥0) (p : (E⊕H)⊕(V⊕Unit)→ℝ≥0) (hp : ∑ i,p i=1)
    (hS : ∀ e : E⊕H,(r:ℝ)*(p (.inl e):ℝ)=2*K)
    (hT : ∀ x : V⊕Unit,(r:ℝ)*(p (.inr x):ℝ)=(g:ℝ))
    (x : I→V) (q : I→OrderedWorldlineRationalTime) :
    (∫w,orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x q
      ∂orderedPlusPhysicalMarkedGibbs s d h g K) =
      commonPoissonFKMean (markedPoissonCircleLaw r p)
        (circleGraphUnpinnedClusters (ghostFieldGraphSrc s h) (ghostFieldGraphDst d)
          ({Sum.inr ()}:Set (V⊕Unit)) (Finset.univ.image fun i=>(q i).val))
        (fun w=>orderedFKColorTrace_allTrue (Measure.dirac true)
          ((fun i j=> (orderedCirclePinnedTrace (ghostFieldGraphSrc s h) (ghostFieldGraphDst d)
            ({Sum.inr ()}:Set (V⊕Unit)) (Finset.univ.image fun k=>(q k).val) w).1
            (.inl (x i),⟨(q i).val,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
            (.inl (x j),⟨(q j).val,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩)),
          fun i=> (orderedCirclePinnedTrace (ghostFieldGraphSrc s h) (ghostFieldGraphDst d)
            ({Sum.inr ()}:Set (V⊕Unit)) (Finset.univ.image fun k=>(q k).val) w).2
            (.inl (x i),⟨(q i).val,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩))) := by
  let S := ghostFieldGraphSrc s h
  let D := ghostFieldGraphDst (H:=H) d
  let Q : Finset ℝ := Finset.univ.image (fun i=>(q i).val)
  let P := ({Sum.inr ()}:Set (V⊕Unit))
  have hQ (u : ℝ) (hu : u∈Q) : u∈Set.Ico (0:ℝ) 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact (orderedRationalFKPoint_real ((0,0),q i)).2.property
  let obs (i : I) : CircleGraphQuery (V⊕Unit) Q :=
    (.inl (x i),⟨(q i).val,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
  let F (a : OrderedFKColorTrace (CircleGraphQuery (V⊕Unit) Q)) :=
    orderedFKColorTrace_allTrue (Measure.dirac true) (fun i j=>a.1 (obs i) (obs j),fun i=>a.2 (obs i))
  have hF (a : OrderedFKColorTrace (CircleGraphQuery (V⊕Unit) Q)) : |F a|≤1 := by
    have hOne : (Measure.dirac true).real ({true}:Set Bool)=1 := by simp [measureReal_def]
    unfold F orderedFKColorTrace_allTrue
    simp only [hOne,ite_self,mul_one]
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨M,j,hM,hq⟩ := orderedFiniteRationalTimes_cofinalMesh q
  have hSpin := orderedPlusMesh_allTrue_tendsto s d h g hg K x q M j hM hq
  have hFK := (orderedWiredTrace_tendsto_marked S D (fun _=>K) (fun _=>hK)
    (g:ℝ) hg P r p hp hS hT Q hQ F hF).comp hM
  apply tendsto_nhds_unique hSpin
  apply hFK.congr
  intro n
  have hCell (i : I) : halfOpenCircleCell (M n) ((q i).val:ℝ)=j n i := by
    rw [←hq n i]
    exact orderedHalfOpenCircleCell_at_meshTime (M n) (j n i)
  have H := orderedGhostPinnedPlus_mesh_eq_trace (M n) s d h K (g:ℝ) x (j n)
  rw [H]
  unfold F orderedMeshPinnedTrace orderedFKPinnedTrace obs
  simp only [Function.comp_apply,hCell,S,D,P]

end TFIMCKG
