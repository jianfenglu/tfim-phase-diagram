module
public import TFIMCKG.OrderedFKWindowJointCodeError
public import TFIMCKG.OrderedFKWindowSqueeze
public import TFIMCKG.OrderedLocalPhysicalGridApproximants

/-! On the same ambient dyadic carrier, the actual normalized finite
free FK probabilities of every fixed-window joint test converge to
the native simple-mark limit. Spatial exhaustion is not exchanged here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical BigOperators Topology NNReal ENNReal

variable {V E I : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)]

theorem orderedFKAmbientFiniteSimpleDecoded_ae (R : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g) :
    ∀ᵐ C ∂orderedFKAmbientFreeDyadicLaw R K hK g hg,OrderedFKAmbientSimpleDecoded C := by
  let μ := orderedFKAmbientFreeDyadicLaw R K hK g hg
  let r := orderedFKAmbientDyadicNNRate K g hK hg.le
  have HM := orderedFKAmbientFreeDyadic_finite_firstTwoMoments R K g hK hg
  have hPad : ∀ᵐ C ∂μ,OrderedFKDyadicZeroPad orderedFKAmbientIsDeath C := by
    unfold OrderedFKDyadicZeroPad
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro i
    by_cases hi : (2:ℕ)^n ≤ i
    · exact (orderedFKAmbientFreeDyadic_invalid_ae R K g hK hg a n i hi).mono (fun _ h _=>h)
    · exact ae_of_all _ (fun _ h=>(hi h).elim)
  filter_upwards [orderedFKAmbientFreeDyadicLaw_consistent R K hK g hg,
    orderedFKDecodedTimes_finite_disjoint_ae orderedFKAmbientIsDeath μ r HM,
    orderedFKDecodedTimes_no_dyadic_ae orderedFKAmbientIsDeath μ r HM,
    orderedFKDyadicEvents_ae_simultaneous orderedFKAmbientIsDeath μ r HM,hPad] with C hc H hd hes hz
  exact ⟨H.1,H.2,hd,fun a n i hi=>orderedFKCodeOccupied_iff_decoded _ _ hc a (hes.2 a) n i hi,hz⟩

theorem orderedFKWindowCodeGridEvent_finite (s d : E→V) (Q : Finset ℝ) (S : Finset I)
    (A : I→OrderedFKWindowAtom V E Q) (f : E⊕V→OrderedFKAmbientTag) (n : ℕ) :
    OrderedFiniteRationalObservable ((orderedFKWindowCodeGridEvent s d Q S A f n).indicator
      (1 : OrderedFKAmbientDyadicCode→ℝ)) := by
  let M := orderedFKDyadicMeshSize n
  let coord : GraphFKEdge V E M→OrderedFKDyadicIndex OrderedFKAmbientTag :=
    fun e=>match e with
    | .inl (a,t) => (f (.inl a),n,t.val)
    | .inr (a,t) => (f (.inr a),n,t.val)
  let F := fun w : GraphFKEdge V E M→Bool=>
    if orderedFKWindowJoint_mesh s d Q S A w then (1:ℝ) else 0
  convert orderedFiniteRationalObservable_of_queries coord F using 1
  funext C
  have he : C∘coord=orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict f C) n := by
    funext e
    rcases e with ⟨a,j⟩|⟨a,j⟩ <;> rfl
  unfold F
  rw [he]
  by_cases h : orderedFKWindowJoint_mesh s d Q S A
      (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict f C) n) <;>
    simp [Set.indicator,orderedFKWindowCodeGridEvent,orderedFKWindowJoint_dyadic,h]

theorem orderedFKWindowJoint_ambient_tendsto (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (s d : E→V) (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q)
    (f : E⊕V→OrderedFKAmbientTag) (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (hSupp : ∀ᵐ C ∂(μ : Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C) :
    Tendsto (fun R=>(orderedFKAmbientFreeDyadicLaw R K hK g hg).real
      (orderedFKWindowCodeEvent s d Q S A f)) atTop
      (𝓝 ((μ : Measure OrderedFKAmbientDyadicCode).real (orderedFKWindowCodeEvent s d Q S A f))) := by
  let r := orderedFKAmbientDyadicNNRate K g hK hg.le
  let c := (orderedFKWindowBadMeshConstant r (orderedFKWindowTagSet f) (Q.card+2)).toReal
  have hGridbad := orderedFKWindowQueryCells_query_separated_eventually Q hQ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hGridbad
  let grid (j : ℕ) := orderedFKWindowCodeGridEvent s d Q S A f (N+j)
  let μs := fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg
  have hErr : Tendsto (fun j : ℕ=>c*((2:ℝ)^(N+j))⁻¹) atTop (𝓝 0) := by
    have hP : Tendsto (fun j : ℕ=>((2:ℝ)⁻¹)^j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [inv_pow,pow_add,mul_assoc,mul_comm,mul_left_comm] using (hP.const_mul (c*((2:ℝ)⁻¹)^N))
  apply orderedFK_uniform_cylinder_approximation
    (grid:=fun j R=>(μs R).real (grid j))
    (b:=fun j=>(μ : Measure OrderedFKAmbientDyadicCode).real (grid j)) hErr
  · intro j
    have hF := orderedFKWindowCodeGridEvent_finite s d Q S A f (N+j)
    have hm : MeasurableSet (grid j) := by
      let F := (grid j).indicator (1 : OrderedFKAmbientDyadicCode→ℝ)
      have hFm : Measurable F := orderedFiniteRationalObservable_measurable hF
      have he : grid j=F ⁻¹' ({1}:Set ℝ) := by
        ext C
        by_cases h : C∈grid j <;> simp [F,Set.indicator,h]
      rw [he]
      exact hFm (measurableSet_singleton _)
    have h := orderedMultitimeCylinder_finiteObservable_tendsto μs μ hμ _ hF
    simpa only [←integral_indicator_one hm,grid] using h
  · intro j
    apply Eventually.of_forall
    intro R
    have h' := hN (N+j) (by omega)
    let _ : IsProbabilityMeasure (μs R) := orderedFKAmbientFreeDyadicLaw_isProbability R K hK g hg
    exact orderedFKWindowJoint_code_probability_error s d Q hQ S A f hf (μs R) r
      (orderedFKAmbientFreeDyadic_finite_firstTwoMoments R K g hK hg)
      (orderedFKAmbientFiniteSimpleDecoded_ae R K g hK hg) (N+j) h'.1 h'.2
  · intro j
    have h' := hN (N+j) (by omega)
    have h := orderedFKWindowJoint_code_probability_error s d Q hQ S A f hf μ r
      (orderedFKAmbientFreeDyadic_limit_firstTwoMoments K g hK hg μ hμ) hSupp (N+j) h'.1 h'.2
    simpa only [abs_sub_comm] using h

end TFIMCKG
