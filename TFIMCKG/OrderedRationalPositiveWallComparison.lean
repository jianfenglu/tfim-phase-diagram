module
public import TFIMCKG.OrderedDisplacedSquareIncidence

/-! At any finite collection of rational marked times, the actual
signed Poisson worldline kernel is dominated by its all-plus wall
kernel. The aligned mesh is cofinal; no approximation or continuity
of the cylinder at a random jump is assumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology NNReal Interval

theorem orderedFiniteRationalTimes_cofinalMesh {I : Type} [Fintype I]
    (q : I→OrderedWorldlineRationalTime) :
    ∃ M : ℕ→ℕ, ∃ j : (n : ℕ)→I→Fin (M n+1),
      Tendsto M atTop atTop ∧ ∀ n i,orderedWorldlineStepTime (M n) (j n i)=((q i).1:ℝ) := by
  obtain ⟨L,k,hk⟩ := orderedFiniteRationalTimes_commonMesh q
  let M (n : ℕ) := (L+1)*(n+1)-1
  have hM (n : ℕ) : M n+1=(L+1)*(n+1) := by
    have hp : 0<(L+1)*(n+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    unfold M
    omega
  let j (n : ℕ) (i : I) : Fin (M n+1) := ⟨(k i).val*(n+1),by
    rw [hM]
    exact Nat.mul_lt_mul_of_pos_right (k i).isLt (Nat.succ_pos _)⟩
  refine ⟨M,j,tendsto_atTop_mono (fun n=>?_) tendsto_id,?_⟩
  · change n≤M n
    have h : n+1≤(L+1)*(n+1) := Nat.le_mul_of_pos_left (n+1) (Nat.succ_pos L)
    rw [←hM n] at h
    omega
  · intro n i
    have hN : (M n:ℝ)+1=((L:ℝ)+1)*((n:ℝ)+1) := by exact_mod_cast hM n
    change (((k i).val*(n+1):ℕ):ℝ)/((M n:ℝ)+1)=((q i).1:ℝ)
    rw [hN,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_div_mul_right _ _ (by positivity : (n:ℝ)+1≠0)]
    exact hk i

def orderedPhysicalAllTrue {A I : Type} [Fintype I]
    (P : A→ℝ→Bool) (x : I→A) (q : I→OrderedWorldlineRationalTime) : ℝ :=
  if ∀ i,P (x i) ((q i).1:ℝ)=true then 1 else 0

theorem orderedPoisson_allTrue_wall_domination
    {I V E H : Type} [Fintype I] [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype E] [Fintype H]
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (s d : E→V) (collar : H→V) (ext : H→ℝ→Bool)
    (hExt : ∀ j,OrderedFiniteJump (fun t=>spin (ext j t)))
    (x : I→V) (q : I→OrderedWorldlineRationalTime) :
    let ν := orderedUniformPoissonWorldline V g
    let F := fun w=>orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x q
    orderedWorldlineTiltMean ν
      (fun w=>orderedWorldlineSignedEnergy s d collar K (orderedPoissonWorldlinePath w) ext) F ≤
    orderedWorldlineTiltMean ν
      (fun w=>orderedWorldlineSignedEnergy s d collar K (orderedPoissonWorldlinePath w) (fun _ _=>true)) F := by
  dsimp only
  obtain ⟨M,j,hM,hq⟩ := orderedFiniteRationalTimes_cofinalMesh q
  let ν := orderedUniformPoissonWorldline V g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum V) g (orderedUniformPoissonRate_tag V g)
  let F := fun w : OrderedPoissonWorldlineSample V=>orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x q
  let FM := fun n (a : SpinConfig (GraphFKVertex V (M n)))=>if ∀ i,a (x i,j n i)=true then (1:ℝ) else 0
  have hF : Measurable F := by
    apply (measurable_of_countable (fun a : I→Bool =>if ∀ i,a i=true then (1:ℝ) else 0)).comp
    exact Measurable.of_eval (fun i=>orderedPoissonWorldlinePath_measurable (x i) ((q i).1:ℝ))
  have hFM (n : ℕ) (w : OrderedPoissonWorldlineSample V) :
      FM n (orderedWorldlineRead orderedPoissonWorldlinePath (M n) w)=F w := by
    simp [FM,F,orderedPhysicalAllTrue,orderedWorldlineRead,hq]
  have hFb : ∀ᵐ w ∂ν, |F w|≤1 := ae_of_all _ (fun w=>by
    unfold F orderedPhysicalAllTrue
    split_ifs <;> norm_num)
  have hOrd n (a b : SpinConfig (GraphFKVertex V (M n))) (hab : disorderedSpinOrdered a b) :
      FM n a≤FM n b := by
    unfold FM
    by_cases ha : ∀ i,a (x i,j n i)=true
    · rw [if_pos ha,if_pos]
      exact fun i=>hab (x i,j n i) (ha i)
    · rw [if_neg ha]
      split_ifs <;> norm_num
  let EL (e : H→ℝ→Bool) (w : OrderedPoissonWorldlineSample V) :=
    orderedWorldlineSignedEnergy s d collar K (orderedPoissonWorldlinePath w) e
  let EM (e : H→ℝ→Bool) (n : ℕ) (w : OrderedPoissonWorldlineSample V) :=
    orderedWorldlineSignedMeshEnergy (M n) s d collar K e
      (orderedWorldlineRead orderedPoissonWorldlinePath (M n) w)
  have ht (e : H→ℝ→Bool) (he : ∀ i,OrderedFiniteJump (fun t=>spin (e i t))) :
      Tendsto (fun n=>orderedWorldlineTiltMean ν (EM e n) F) atTop
        (𝓝 (orderedWorldlineTiltMean ν (EL e) F)) := by
    let H := Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d collar K e he)
    apply orderedWorldlineTiltMean_tendsto ν (EM e) (fun _=>F) (EL e) F H.C 1 (by norm_num)
      (fun n=>H.measMesh (M n)) (fun _=>hF) H.measEnergy hF
      (fun n=>H.boundMesh (M n)) (fun _=>hFb) H.boundEnergy
    · filter_upwards [H.limitEnergy] with w hw
      exact hw.comp hM
    · exact ae_of_all _ (fun _=>tendsto_const_nhds)
  let U := orderedWorldlineUnweightedMeshRegistration_actualPoisson s d
    (orderedUniformPoissonRate V g) (orderedUniformPoissonTag V) (orderedUniformPoissonTag_sum V)
    g (orderedUniformPoissonRate_tag V g) hg
  have hReg (e : H→ℝ→Bool) (n : ℕ) :=
    orderedWorldlineSignedMeshRegistration_of_unweighted ν orderedPoissonWorldlinePath s d collar K
      (g:ℝ) e U (M n) (FM n)
  have hLimL := ht ext hExt
  have hLimR := ht (fun _ _=>true) (fun _=>orderedFiniteJump_const _)
  apply le_of_tendsto_of_tendsto' hLimL hLimR
  intro n
  have hCmp := (orderedSignedWorldlineMeshMean_sandwich (M n) s d collar K g hK hg
    (fun i k=>ext i (orderedWorldlineStepTime (M n) k)) (FM n) (hOrd n)).2
  rw [hReg ext n,hReg (fun _ _=>true) n] at hCmp
  simp_rw [hFM] at hCmp
  exact hCmp

end TFIMCKG
