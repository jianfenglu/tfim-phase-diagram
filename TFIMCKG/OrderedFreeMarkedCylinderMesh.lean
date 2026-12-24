module
public import TFIMCKG.OrderedFKAllTrueDomain
public import TFIMCKG.OrderedPinnedCanonicalPhysicalPhaseExistence

/-! Free marked cylinder probabilities are the limits of the exact
no-field spin cylinder probabilities along common rational meshes. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical BigOperators Topology NNReal Interval

variable {I V W E F : Type} [Fintype I] [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [Nonempty V] [Nonempty W] [DecidableEq V] [DecidableEq W]
variable [MeasurableSpace V] [MeasurableSpace W] [MeasurableSingletonClass V] [MeasurableSingletonClass W]

def orderedFreePhysicalMarkedGibbs (s d : E→V) (g : ℝ≥0) (K : ℝ) :
    Measure (OrderedPoissonWorldlineSample V) :=
  orderedNormalizedGibbsWeight (orderedUniformPoissonWorldline V g)
    (fun w=>orderedWorldlineSignedEnergy s d (Empty.elim : Empty→V) K
      (orderedPoissonWorldlinePath w) Empty.elim)

theorem orderedFreeMesh_allTrue_tendsto
    (s d : E→V) (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ)
    (x : I→V) (q : I→OrderedWorldlineRationalTime) (M : ℕ→ℕ)
    (j : (n : ℕ)→I→Fin (M n+1)) (hM : Tendsto M atTop atTop)
    (hq : ∀ n i,orderedWorldlineStepTime (M n) (j n i)=((q i).1:ℝ)) :
    Tendsto (fun n=>disorderedIsingMean (graphFKSrc s) (graphFKDst d)
      (graphFKCoupling (M n) (fun _=>K) (g:ℝ)) (fun _=>0)
      (fun a=>if ∀ i,a (x i,j n i)=true then (1:ℝ) else 0)) atTop
      (𝓝 (∫w,orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x q
        ∂orderedFreePhysicalMarkedGibbs s d g K)) := by
  let ν := orderedUniformPoissonWorldline V g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum V) g (orderedUniformPoissonRate_tag V g)
  let c : Empty→V := Empty.elim
  let ext : Empty→ℝ→Bool := Empty.elim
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
  let E := fun w=>orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath w) ext
  let EM (n : ℕ) (w : OrderedPoissonWorldlineSample V) :=
    orderedWorldlineSignedMeshEnergy (M n) s d c K ext
      (orderedWorldlineRead orderedPoissonWorldlinePath (M n) w)
  let H := Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d c K ext
    (fun i=>Empty.elim i))
  have ht : Tendsto (fun n=>orderedWorldlineTiltMean ν (EM n) F) atTop
      (𝓝 (orderedWorldlineTiltMean ν E F)) := by
    apply orderedWorldlineTiltMean_tendsto ν EM (fun _=>F) E F H.C 1 (by norm_num)
      (fun n=>H.measMesh (M n)) (fun _=>hF) H.measEnergy hF
      (fun n=>H.boundMesh (M n)) (fun _=>hFb) H.boundEnergy
    · filter_upwards [H.limitEnergy] with w hw
      exact hw.comp hM
    · exact ae_of_all _ (fun _=>tendsto_const_nhds)
  have hL : (∫w,F w ∂orderedFreePhysicalMarkedGibbs s d g K)=orderedWorldlineTiltMean ν E F :=
    orderedNormalizedGibbs_integral_eq_tiltMean ν E F H.measEnergy _
      (fun w=>orderedSignedEnergy_abs_bound s d c K (orderedPoissonWorldlinePath w) ext)
  change Tendsto _ atTop (𝓝 (∫w,F w ∂orderedFreePhysicalMarkedGibbs s d g K))
  rw [hL]
  apply ht.congr
  intro n
  let U := orderedWorldlineUnweightedMeshRegistration_actualPoisson s d
    (orderedUniformPoissonRate V g) (orderedUniformPoissonTag V) (orderedUniformPoissonTag_sum V)
    g (orderedUniformPoissonRate_tag V g) hg
  have h := orderedWorldlineSignedMeshRegistration_of_unweighted ν orderedPoissonWorldlinePath s d c K
    (g:ℝ) ext U (M n) (FM n)
  simp_rw [hFbm] at h
  have hB : orderedSignedWorldlineMeshField (M n) K c (fun i k=>ext i (orderedWorldlineStepTime (M n) k))=0 := by
    funext z
    simp [orderedSignedWorldlineMeshField,c]
  unfold orderedSignedWorldlineMeshMean at h
  rw [hB] at h
  exact h.symm

theorem orderedFreePhysicalMarked_allTrue_embedding
    (ev : V↪W) (ee : E↪F) (s d : E→V) (S D : F→W)
    (hi : ∀ e,(ev (s e)=S (ee e) ∧ ev (d e)=D (ee e)) ∨
      (ev (s e)=D (ee e) ∧ ev (d e)=S (ee e)))
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (x : I→V) (q : I→OrderedWorldlineRationalTime) :
    (∫ w,orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x q
      ∂orderedFreePhysicalMarkedGibbs s d g K)≤
    ∫ w,orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) (ev∘x) q
      ∂orderedFreePhysicalMarkedGibbs S D g K := by
  obtain ⟨M,j,hM,hq⟩ := orderedFiniteRationalTimes_cofinalMesh q
  apply le_of_tendsto_of_tendsto'
    (orderedFreeMesh_allTrue_tendsto s d g hg K x q M j hM hq)
    (orderedFreeMesh_allTrue_tendsto S D g hg K (ev∘x) q M j hM hq)
  intro n
  let et : Fin (M n+1)↪Fin (M n+1) := Function.Embedding.refl _
  let ep : GraphFKVertex V (M n)↪GraphFKVertex W (M n) := ev.prodMap et
  let ef : GraphFKEdge V E (M n)↪GraphFKEdge W F (M n) := (ee.prodMap et).sumMap ep
  let mark := fun i : I=>(x i,j n i)
  let P : Finset (GraphFKVertex V (M n)) := Finset.univ.image mark
  have hL (a : SpinConfig (GraphFKVertex V (M n))) :
      (∀ z∈P,a z=true) ↔ ∀ i,a (x i,j n i)=true := by
    constructor
    · intro h i
      exact h _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · intro h z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact h i
  have hR (a : SpinConfig (GraphFKVertex W (M n))) :
      (∀ z∈P.image ep,a z=true) ↔ ∀ i,a ((ev∘x) i,j n i)=true := by
    constructor
    · intro h i
      exact h _ (Finset.mem_image.mpr ⟨mark i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩)
    · intro h z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      exact h i
  have hc (e : GraphFKEdge V E (M n)) :
      (ep (graphFKSrc s e)=graphFKSrc S (ef e) ∧ ep (graphFKDst d e)=graphFKDst D (ef e)) ∨
      (ep (graphFKSrc s e)=graphFKDst D (ef e) ∧ ep (graphFKDst d e)=graphFKSrc S (ef e)) := by
    rcases e with ⟨e,t⟩|⟨e,t⟩
    · rcases hi e with hh|hh
      · exact .inl ⟨congrArg (fun z=>(z,t)) hh.1,congrArg (fun z=>(z,t)) hh.2⟩
      · exact .inr ⟨congrArg (fun z=>(z,t)) hh.1,congrArg (fun z=>(z,t)) hh.2⟩
    · exact .inl ⟨rfl,rfl⟩
  have h := orderedIsingNoField_allTrue_embedding ep ef (graphFKSrc s) (graphFKDst d)
    (graphFKSrc S) (graphFKDst D)
    (graphFKCoupling (M n) (fun _=>K) (g:ℝ)) (graphFKCoupling (M n) (fun _=>K) (g:ℝ))
    (graphFKCoupling_nonneg _ _ _ hg (fun _=>hK)) (by rintro (⟨e,t⟩|⟨e,t⟩) <;> rfl) hc P
  simp_rw [hL,hR] at h
  exact h

end TFIMCKG
