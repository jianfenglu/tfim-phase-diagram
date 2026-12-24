module
public import TFIMCKG.OrderedFKFinitePhysicalMarkLaw
public import TFIMCKG.OrderedWiredPhysicalColorRegistration

/-! Literal normalized wired FK probability on true finite marked samples.
The fugacity counts only clusters missing the entire pinned column set. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators NNReal ENNReal Topology

private theorem orderedWiredMark_stabilizedCount_eq {Ω : Type*} (f : ℕ → Ω → ℕ) (w : Ω) (v : ℕ)
    (h : ∀ᶠ m in atTop, f m w = v) : orderedFK_stabilizedCount f w = v := by
  have he : ∃ u, ∀ᶠ m in atTop, f m w = u := ⟨v,h⟩
  unfold orderedFK_stabilizedCount
  rw [dite_eq_left he]
  obtain ⟨m,a,b⟩ := (he.choose_spec.and h).exists
  exact a.symm.trans b

private theorem orderedWiredMark_measurable_stabilizedCount {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℕ) (hf : ∀ m, Measurable (f m)) : Measurable (orderedFK_stabilizedCount f) := by
  let B := fun v : ℕ => {w | ∀ᶠ m in atTop, f m w = v}
  have hB (v : ℕ) : MeasurableSet (B v) := by
    have hset : B v = ⋃ k : ℕ, ⋂ m : ℕ, ⋂ _ : m ≥ k, (f m) ⁻¹' {v} := by
      ext w
      simp [B,Filter.eventually_atTop]
    rw [hset]
    exact MeasurableSet.iUnion (fun k => MeasurableSet.iInter (fun m =>
      MeasurableSet.iInter (fun _ : m ≥ k => hf m (measurableSet_singleton v))))
  have hpre (v : ℕ) : MeasurableSet (orderedFK_stabilizedCount f ⁻¹' {v}) := by
    let D := (⋃ j : ℕ, B j)ᶜ
    have hD : MeasurableSet D := (MeasurableSet.iUnion hB).compl
    have he : orderedFK_stabilizedCount f ⁻¹' {v} = B v ∪ (if v = 0 then D else ∅) := by
      ext w
      by_cases h : ∃ j, ∀ᶠ m in atTop, f m w = j
      · obtain ⟨j,hj⟩ := h
        have hnd : w ∉ D := by simpa [D,B] using (show ∃ j, ∀ᶠ m in atTop, f m w = j from ⟨j,hj⟩)
        have hmem : w ∈ B v ↔ j = v := by
          constructor
          · intro hh
            obtain ⟨m,a,b⟩ := (hj.and hh).exists
            exact a.symm.trans b
          · rintro rfl
            exact hj
        simp [orderedWiredMark_stabilizedCount_eq f w j hj,hmem,hnd]
      · have hd : w ∈ D := by simpa [D,B] using h
        have hb : w ∉ B v := fun hv => h ⟨v,hv⟩
        simp only [Set.mem_preimage,Set.mem_singleton_iff]
        rw [show orderedFK_stabilizedCount f w = 0 by unfold orderedFK_stabilizedCount; rw [dite_eq_right h]]
        simp [hb,hd,eq_comm]
    rw [he]
    exact (hB v).union (by split <;> simp [hD])
  intro s _
  rw [show orderedFK_stabilizedCount f ⁻¹' s = ⋃ j : s, orderedFK_stabilizedCount f ⁻¹' {j.1} by
    ext w
    simp]
  exact MeasurableSet.iUnion (fun j => hpre j.1)


variable {V E : Type} [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)]
variable [MeasurableSingletonClass (E ⊕ V)]

def orderedWiredFKMeasurableClusterCount (s d : E→V) (P : Set V) (w : PoissonIIDMarks ((E⊕V)×ℝ)) : ℕ :=
  orderedFK_stabilizedCount (fun M z=>graphMeshUnpinnedClusters M s d P (graphPoissonSampleOpen z.2 M)) w

theorem orderedWiredFKMeasurableClusterCount_measurable (s d : E→V) (P : Set V) :
    Measurable (orderedWiredFKMeasurableClusterCount s d P) :=
  orderedWiredMark_measurable_stabilizedCount _ (fun M=>
    orderedFK_markedMeshObservable_measurable M (graphMeshUnpinnedClusters M s d P))

omit [MeasurableSingletonClass (E⊕V)] in
theorem orderedWiredFKMeasurableClusterCount_eq_circle_ae (s d : E→V) (P : Set V)
    (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ x,p x=1)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1) :
    orderedWiredFKMeasurableClusterCount s d P =ᵐ[markedPoissonCircleLaw r p]
      circleGraphUnpinnedClusters s d P Q := by
  filter_upwards [graphMeshUnpinnedClusters_eventually s d P r p hp Q hQ] with w hw
  exact orderedWiredMark_stabilizedCount_eq _ _ _ hw

omit [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)] in
theorem orderedWiredFKMeasurableClusterCount_bound (s d : E→V) (P : Set V)
    (w : PoissonIIDMarks ((E⊕V)×ℝ)) :
    orderedWiredFKMeasurableClusterCount s d P w≤Fintype.card V+w.1 := by
  unfold orderedWiredFKMeasurableClusterCount orderedFK_stabilizedCount
  split
  · rename_i h
    obtain ⟨M,hM⟩ := h.choose_spec.exists
    exact hM ▸ ((graphMeshUnpinnedClusters_le M s d P _).trans
      (graphPoissonSample_cluster_bound M s d w.2))
  · exact Nat.zero_le _

def orderedWiredFKCircleMarkWeight (s d : E→V) (P : Set V) (w : PoissonIIDMarks ((E⊕V)×ℝ)) : ℝ :=
  (2:ℝ)^(orderedWiredFKMeasurableClusterCount s d P w)

theorem orderedWiredFKCircleMarkWeight_measurable (s d : E→V) (P : Set V) :
    Measurable (orderedWiredFKCircleMarkWeight s d P) :=
  (measurable_of_countable (fun n : ℕ=>(2:ℝ)^n)).comp
    (orderedWiredFKMeasurableClusterCount_measurable s d P)

theorem orderedWiredFKCircleMarkWeight_integrable (s d : E→V) (P : Set V)
    (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ x,p x=1) :
    Integrable (orderedWiredFKCircleMarkWeight s d P) (markedPoissonCircleLaw r p) := by
  let N := fun w : PoissonIIDMarks ((E⊕V)×ℝ)=>w.1
  have hN := markedPoissonCircle_total_hasLaw r p hp
  have hI : Integrable (fun w : PoissonIIDMarks ((E⊕V)×ℝ)=>(2:ℝ)^Fintype.card V*(2:ℝ)^(N w))
      (markedPoissonCircleLaw r p) :=
    (hN.integrable_comp (poissonMeasure_powMoment r 2 (by norm_num)).1).const_mul _
  apply hI.mono' (orderedWiredFKCircleMarkWeight_measurable s d P).aestronglyMeasurable
  exact ae_of_all _ (fun w=>by
    rw [Real.norm_of_nonneg (by unfold orderedWiredFKCircleMarkWeight; positivity),←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (orderedWiredFKMeasurableClusterCount_bound s d P w))

theorem orderedWiredFKCircleMarkWeight_integral_pos (s d : E→V) (P : Set V)
    (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ x,p x=1) :
    0<∫w,orderedWiredFKCircleMarkWeight s d P w ∂markedPoissonCircleLaw r p := by
  let _ : IsProbabilityMeasure (markedPoissonCircleLaw r p) := markedPoissonCircle_isProbabilityMeasure r p hp
  have hn (w : PoissonIIDMarks ((E⊕V)×ℝ)) : (1:ℝ)≤orderedWiredFKCircleMarkWeight s d P w :=
    one_le_pow₀ (by norm_num)
  have h := integral_mono (integrable_const (1:ℝ)) (orderedWiredFKCircleMarkWeight_integrable s d P r p hp) hn
  exact (show (0:ℝ)<1 by norm_num).trans_le (by simpa using h)

def orderedNormalizedWiredFKCircleMarks (s d : E→V) (P : Set V) (r : ℝ≥0) (p : E⊕V→ℝ≥0) :
    Measure (PoissonIIDMarks ((E⊕V)×ℝ)) :=
  let ν := markedPoissonCircleLaw r p
  let W := orderedWiredFKCircleMarkWeight s d P
  ν.withDensity (fun w=>ENNReal.ofReal (W w/(∫z,W z ∂ν)))

theorem orderedNormalizedWiredFKCircleMarks_integral (s d : E→V) (P : Set V)
    (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ x,p x=1)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (F : PoissonIIDMarks ((E⊕V)×ℝ)→ℝ) :
    (∫w,F w ∂orderedNormalizedWiredFKCircleMarks s d P r p)=
      commonPoissonFKMean (markedPoissonCircleLaw r p) (circleGraphUnpinnedClusters s d P Q) F := by
  let ν := markedPoissonCircleLaw r p
  let W := orderedWiredFKCircleMarkWeight s d P
  let z := ∫w,W w ∂ν
  have hz : 0<z := orderedWiredFKCircleMarkWeight_integral_pos s d P r p hp
  have hm : Measurable W := orderedWiredFKCircleMarkWeight_measurable s d P
  change (∫w,F w ∂ν.withDensity (fun w=>ENNReal.ofReal (W w/z)))=_
  rw [integral_withDensity_eq_integral_toReal_smul ((hm.div_const z).ennreal_ofReal)
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  have he : (∫w,(ENNReal.ofReal (W w/z)).toReal • F w ∂ν)=z⁻¹*(∫w,W w*F w ∂ν) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun w=>by
      change (ENNReal.ofReal (W w/z)).toReal • F w=z⁻¹*(W w*F w)
      have hw : 0≤W w := by unfold W orderedWiredFKCircleMarkWeight; positivity
      rw [ENNReal.toReal_ofReal (div_nonneg hw hz.le),smul_eq_mul,div_eq_mul_inv]
      ring)
  rw [he]
  have hK := orderedWiredFKMeasurableClusterCount_eq_circle_ae s d P r p hp Q hQ
  have hW : W=ᵐ[ν] fun w=>(2:ℝ)^(circleGraphUnpinnedClusters s d P Q w) := by
    filter_upwards [hK] with w h
    exact congrArg (fun n : ℕ=>(2:ℝ)^n) h
  have hpF : (∫w,W w*F w ∂ν)=(∫w,(2:ℝ)^(circleGraphUnpinnedClusters s d P Q w)*F w ∂ν) := by
    apply integral_congr_ae
    filter_upwards [hW] with w h
    rw [h]
  unfold commonPoissonFKMean
  rw [hpF,←integral_congr_ae hW]
  change z⁻¹*(∫w,(2:ℝ)^(circleGraphUnpinnedClusters s d P Q w)*F w ∂ν) =
    (∫w,(2:ℝ)^(circleGraphUnpinnedClusters s d P Q w)*F w ∂ν)/z
  ring

theorem orderedNormalizedWiredFKCircleMarks_isProbability (s d : E→V) (P : Set V)
    (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ x,p x=1) :
    IsProbabilityMeasure (orderedNormalizedWiredFKCircleMarks s d P r p) := by
  apply (isProbabilityMeasure_iff_real).2
  have hz : (∫w,orderedWiredFKCircleMarkWeight s d P w ∂markedPoissonCircleLaw r p)≠0 :=
    (orderedWiredFKCircleMarkWeight_integral_pos s d P r p hp).ne'
  have hW : orderedWiredFKCircleMarkWeight s d P =ᵐ[markedPoissonCircleLaw r p]
      fun w=>(2:ℝ)^(circleGraphUnpinnedClusters s d P ∅ w) := by
    filter_upwards [orderedWiredFKMeasurableClusterCount_eq_circle_ae s d P r p hp ∅ (by simp)] with w h
    exact congrArg (fun n : ℕ=>(2:ℝ)^n) h
  have h := orderedNormalizedWiredFKCircleMarks_integral s d P r p hp ∅ (by simp) (fun _=>1)
  rw [integral_const,smul_eq_mul,mul_one,commonPoissonFKMean] at h
  simp only [mul_one] at h
  rw [←integral_congr_ae hW,div_self hz] at h
  exact h



variable [Nonempty V]

def orderedPhysicalFKWiredMarkLaw (s d : E→V) (P : Set V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g) :
    Measure (PoissonIIDMarks ((E⊕V)×ℝ)) :=
  orderedNormalizedWiredFKCircleMarks s d P (graphPoissonTotalIntensity (V:=V) J hJ g hg.le)
    (orderedGraphPhysicalTagMass J hJ g hg)

theorem orderedPhysicalFKWiredMarkLaw_isProbability (s d : E→V) (P : Set V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g) :
    IsProbabilityMeasure (orderedPhysicalFKWiredMarkLaw s d P J hJ g hg) :=
  orderedNormalizedWiredFKCircleMarks_isProbability s d P (graphPoissonTotalIntensity (V:=V) J hJ g hg.le)
    _ (orderedGraphPhysicalTagMass_sum J hJ g hg)

theorem orderedPhysicalFKWiredMarkLaw_integral (s d : E→V) (P : Set V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (F : PoissonIIDMarks ((E⊕V)×ℝ)→ℝ) :
    (∫w,F w ∂orderedPhysicalFKWiredMarkLaw s d P J hJ g hg)=
      commonPoissonFKMean (graphPoissonPhysicalLaw J hJ g hg.le) (circleGraphUnpinnedClusters s d P Q) F :=
  orderedNormalizedWiredFKCircleMarks_integral s d P (graphPoissonTotalIntensity (V:=V) J hJ g hg.le)
    _ (orderedGraphPhysicalTagMass_sum J hJ g hg) Q hQ F

omit [MeasurableSingletonClass (E⊕V)] [Nonempty V] in
theorem orderedPhysicalFKWiredMarkLaw_absolutelyContinuous (s d : E→V) (P : Set V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g) :
    orderedPhysicalFKWiredMarkLaw s d P J hJ g hg ≪ graphPoissonPhysicalLaw J hJ g hg.le := by
  unfold orderedPhysicalFKWiredMarkLaw orderedNormalizedWiredFKCircleMarks
  exact withDensity_absolutelyContinuous _ _

omit [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)] in
theorem orderedGraphPhysicalTagMass_total_mul (J : E→ℝ) (hJ : ∀ e,0≤J e)
    (g : ℝ) (hg : 0<g) (x : E⊕V) :
    graphPoissonTotalIntensity (V:=V) J hJ g hg.le * orderedGraphPhysicalTagMass J hJ g hg x =
      graphPoissonMarkIntensity J hJ g hg.le x := by
  let r := graphPoissonTotalIntensity (V:=V) J hJ g hg.le
  have hr : 0<r := by
    have hl := Finset.single_le_sum (s:=(Finset.univ : Finset (E⊕V)))
      (f:=graphPoissonMarkIntensity J hJ g hg.le) (fun _ _=>zero_le)
      (Finset.mem_univ (.inr (Classical.choice ‹Nonempty V›)))
    exact (show 0<(⟨g,hg.le⟩ : ℝ≥0) from hg).trans_le hl
  unfold orderedGraphPhysicalTagMass
  change r * (_ / r)=_
  rw [mul_comm,div_mul_cancel₀ _ hr.ne']

section PhysicalPlus
variable {V₀ E₀ H I : Type} [Fintype V₀] [Fintype E₀] [Fintype H] [Fintype I]
variable [DecidableEq V₀] [Nonempty V₀] [MeasurableSpace V₀] [MeasurableSingletonClass V₀]
variable [MeasurableSpace ((E₀⊕H)⊕(V₀⊕Unit))] [MeasurableSingletonClass ((E₀⊕H)⊕(V₀⊕Unit))]

def orderedPhysicalPlusQueryTimes (q : I→OrderedWorldlineRationalTime) : Finset ℝ :=
  Finset.univ.image (fun i=>(q i).val)

def orderedPhysicalPlusQuery (x : I→V₀) (q : I→OrderedWorldlineRationalTime) (i : I) :
    CircleGraphQuery (V₀⊕Unit) (orderedPhysicalPlusQueryTimes q) :=
  (.inl (x i),⟨(q i).val,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)

def orderedPhysicalPlusCircleTrace (s d : E₀→V₀) (h : H→V₀)
    (x : I→V₀) (q : I→OrderedWorldlineRationalTime)
    (w : PoissonIIDMarks (((E₀⊕H)⊕(V₀⊕Unit))×ℝ)) : OrderedFKColorTrace I :=
  let a := orderedCirclePinnedTrace (ghostFieldGraphSrc s h) (ghostFieldGraphDst d)
    ({Sum.inr ()}:Set (V₀⊕Unit)) (orderedPhysicalPlusQueryTimes q) w
  (fun i j=>a.1 (orderedPhysicalPlusQuery x q i) (orderedPhysicalPlusQuery x q j),
    fun i=>a.2 (orderedPhysicalPlusQuery x q i))

theorem orderedPlusPhysical_allTrue_eq_wiredMarkLaw_integral
    (s d : E₀→V₀) (h : H→V₀) (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (x : I→V₀) (q : I→OrderedWorldlineRationalTime) :
    (∫w,orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x q
      ∂orderedPlusPhysicalMarkedGibbs s d h g K) =
      ∫ w,orderedFKColorTrace_allTrue (Measure.dirac true) (orderedPhysicalPlusCircleTrace s d h x q w)
        ∂orderedPhysicalFKWiredMarkLaw (ghostFieldGraphSrc s h) (ghostFieldGraphDst d)
          ({Sum.inr ()}:Set (V₀⊕Unit)) (fun _=>K) (fun _=>hK) (g:ℝ) hg := by
  let J := fun _ : E₀⊕H=>K
  let hJ := fun _ : E₀⊕H=>hK
  let r := graphPoissonTotalIntensity (V:=V₀⊕Unit) J hJ (g:ℝ) hg.le
  let p := orderedGraphPhysicalTagMass (V:=V₀⊕Unit) J hJ (g:ℝ) hg
  let Q := orderedPhysicalPlusQueryTimes q
  have hQ (u : ℝ) (hu : u∈Q) : u∈Set.Ico (0:ℝ) 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact (orderedRationalFKPoint_real ((0,0),q i)).2.property
  have hS (e : E₀⊕H) : (r:ℝ)*(p (.inl e):ℝ)=2*K := by
    rw [←NNReal.coe_mul,orderedGraphPhysicalTagMass_total_mul J hJ (g:ℝ) hg]
    rfl
  have hT (z : V₀⊕Unit) : (r:ℝ)*(p (.inr z):ℝ)=(g:ℝ) := by
    rw [←NNReal.coe_mul,orderedGraphPhysicalTagMass_total_mul J hJ (g:ℝ) hg]
    rfl
  rw [orderedPhysicalFKWiredMarkLaw_integral _ _ _ _ _ _ _ Q hQ]
  exact orderedPlusPhysical_allTrue_eq_markedWiredTrace s d h g hg K hK r p
    (orderedGraphPhysicalTagMass_sum J hJ (g:ℝ) hg) hS hT x q

end PhysicalPlus

end TFIMCKG
