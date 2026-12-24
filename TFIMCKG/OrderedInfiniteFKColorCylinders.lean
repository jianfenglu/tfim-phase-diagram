module
public import TFIMCKG.OrderedInfiniteFKRationalAddresses
public import TFIMCKG.OrderedShiftedBoxLimit
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-! Integrating the actual infinite iid tape requires only the finite
observation partition and the unbounded-hit flags. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology

theorem orderedFKFairBit_true : orderedFKFairBitLaw ({true}:Set Bool) = (2:ℝ≥0∞)⁻¹ := by
  simp [orderedFKFairBitLaw,Measure.add_apply,Measure.smul_apply,smul_eq_mul,div_eq_mul_inv]

theorem orderedFKFairTape_allTrue (J : Finset ℕ) :
    orderedFKFairColorTape (orderedPositiveRationalCylinder J) =
      ((2:ℝ≥0∞)⁻¹)^J.card := by
  have h : orderedPositiveRationalCylinder J =
      cylinder J (Set.pi Set.univ (fun _ : J=>({true}:Set Bool))) := by
    ext B
    simp only [orderedPositiveRationalCylinder,Set.mem_ofPred_eq,cylinder,Set.mem_preimage,
      Set.mem_pi,Set.mem_univ,true_implies,Set.mem_singleton_iff]
    exact ⟨fun H j=>H j.val j.property,fun H j hj=>H ⟨j,hj⟩⟩
  rw [h,orderedFKFairColorTape,Measure.infinitePi_cylinder (fun _ : ℕ=>orderedFKFairBitLaw)
    (MeasurableSet.pi Set.countable_univ (fun _ _=>measurableSet_singleton _)),
    Measure.pi_pi]
  simp [orderedFKFairBit_true]

abbrev OrderedFKColorTrace (I : Type*) := (I→I→Bool) × (I→Bool)

def orderedFKColorTrace_freeLabels {I : Type*} [Fintype I] (P : OrderedFKColorTrace I) :
    Finset (I→Bool) :=
  (Finset.univ.filter (fun i=>P.2 i=false)).image (fun i j=>!P.2 j && P.1 i j)

def orderedFKColorTrace_allTrue {I : Type*} [Fintype I]
    (ρ : Measure Bool) (P : OrderedFKColorTrace I) : ℝ :=
  ((2:ℝ)⁻¹)^(orderedFKColorTrace_freeLabels P).card *
    (if ∃ i,P.2 i=true then ρ.real {true} else 1)

theorem orderedFK_card_image_eq_of_kernel {I A B : Type*} [DecidableEq A] [DecidableEq B] (D : Finset I)
    (f : I→A) (g : I→B)
    (he : ∀ i∈D,∀ j∈D, f i=f j ↔ g i=g j) :
    (D.image f).card=(D.image g).card := by
  have hrep (x : A) (hx : x∈D.image f) : ∃ i∈D,f i=x := Finset.mem_image.mp hx
  let rep (x : A) (hx : x∈D.image f) := Classical.choose (hrep x hx)
  have hr (x : A) (hx : x∈D.image f) : rep x hx∈D ∧ f (rep x hx)=x :=
    Classical.choose_spec (hrep x hx)
  refine Finset.card_bij (fun x hx=>g (rep x hx))
    (fun x hx=>Finset.mem_image.mpr ⟨_,(hr x hx).1,rfl⟩) ?_ ?_
  · intro x hx y hy hh
    exact (hr x hx).2.symm.trans (((he _ (hr x hx).1 _ (hr y hy).1).mpr hh).trans (hr y hy).2)
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    let hfi : f i∈D.image f := Finset.mem_image.mpr ⟨i,hi,rfl⟩
    exact ⟨f i,hfi,(he _ (hr _ hfi).1 _ hi).mp (hr _ hfi).2⟩

variable {I : Type*} {G : Type*} [MeasurableSpace G]
variable {inside : ℕ→OrderedContinuumFKPoint→OrderedContinuumFKPoint→Set G}
variable {μ : Measure G}

def orderedInfiniteFKColorTrace (obs : I→OrderedContinuumFKPoint) (w : G) : OrderedFKColorTrace I :=
  (fun i j=>(if w∈orderedContinuumFKReached inside (obs i) (obs j) then true else false),
    fun i=>(if w∈orderedContinuumFKUnbounded inside (obs i) then true else false))

theorem orderedInfiniteFKColorTrace_measurable
    (A : OrderedInfiniteFKColorAddresses μ inside) (obs : I→OrderedContinuumFKPoint)
    (hm : ∀ i j,MeasurableSet (orderedContinuumFKReached inside (obs i) (obs j))) :
    Measurable (orderedInfiniteFKColorTrace (inside:=inside) obs) := by
  unfold orderedInfiniteFKColorTrace
  exact (Measurable.of_eval (fun i=>Measurable.of_eval (fun j=>Measurable.ite (hm i j) measurable_const measurable_const))).prodMk
    (Measurable.of_eval (fun i=>Measurable.ite (A.unbounded_measurable (obs i)) measurable_const measurable_const))

theorem orderedInfiniteFKColorTrace_freeLabels_card
    [Fintype I] (A : OrderedInfiniteFKColorAddresses μ inside) (obs : I→OrderedContinuumFKPoint) :
    ∀ᵐ w ∂μ, (orderedFKColorTrace_freeLabels (orderedInfiniteFKColorTrace (inside:=inside) obs w)).card =
      ((Finset.univ.filter (fun i=>w∉orderedContinuumFKUnbounded inside (obs i))).image
        (fun i=>A.address w (obs i))).card := by
  filter_upwards [A.finite_class_address] with w hw
  let D := Finset.univ.filter (fun i=>w∉orderedContinuumFKUnbounded inside (obs i))
  let row (i j : I) : Bool :=
    !(if w∈orderedContinuumFKUnbounded inside (obs j) then true else false) &&
      (if w∈orderedContinuumFKReached inside (obs i) (obs j) then true else false)
  have hD : Finset.univ.filter (fun i : I=>(if w∈orderedContinuumFKUnbounded inside (obs i) then true else false)=false)
      = D := by ext i; simp [D]
  unfold orderedFKColorTrace_freeLabels orderedInfiniteFKColorTrace
  dsimp only
  rw [hD]
  change (D.image row).card=(D.image (fun i=>A.address w (obs i))).card
  apply orderedFK_card_image_eq_of_kernel
  have hnot (i : I) (hi : i∈D) : w∉orderedContinuumFKUnbounded inside (obs i) :=
    (Finset.mem_filter.mp hi).2
  intro i hi j hj
  constructor
  · intro he
    have hii := (hw (obs i) (obs i) (hnot i hi) (hnot i hi)).mp rfl
    have hji : w∈orderedContinuumFKReached inside (obs j) (obs i) := by
      have hh := congrFun he i
      simpa [row,hnot i hi,hii,eq_comm] using hh
    exact ((hw (obs j) (obs i) (hnot j hj) (hnot i hi)).mpr hji).symm
  · intro h
    funext k
    by_cases hk : w∈orderedContinuumFKUnbounded inside (obs k)
    · simp [row,hk]
    · have he : w∈orderedContinuumFKReached inside (obs i) (obs k) ↔
          w∈orderedContinuumFKReached inside (obs j) (obs k) := by
        rw [←hw _ _ (hnot i hi) hk,←hw _ _ (hnot j hj) hk,h]
      simp only [row,he]


def orderedInfiniteFKRationalRead (f : OrderedContinuumFKPoint→Bool) : OrderedGlobalRationalPath :=
  fun p=>f (orderedRationalFKPoint_real p)

theorem orderedInfiniteFKRationalRead_measurable : Measurable orderedInfiniteFKRationalRead :=
  Measurable.of_eval (fun p=>measurable_pi_apply (orderedRationalFKPoint_real p))

def orderedInfiniteFKRationalPaintLaw (A : OrderedInfiniteFKColorAddresses μ inside)
    (ρ : Measure Bool) : Measure OrderedGlobalRationalPath :=
  Measure.map (orderedInfiniteFKRationalRead∘orderedInfiniteFKPaint inside A.address)
    ((μ.prod orderedFKFairColorTape).prod ρ)

instance orderedInfiniteFKRationalPaintLaw_probability [IsProbabilityMeasure μ]
    (A : OrderedInfiniteFKColorAddresses μ inside) (ρ : Measure Bool) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (orderedInfiniteFKRationalPaintLaw A ρ) :=
  (Measure.isProbabilityMeasure_map_iff
    (orderedInfiniteFKRationalRead_measurable.comp (orderedInfiniteFKPaint_measurable A)).aemeasurable).mpr inferInstance

theorem orderedInfiniteFKRationalPaintLaw_fixed [IsProbabilityMeasure μ] (A : OrderedInfiniteFKColorAddresses μ inside) (b : Bool) :
    orderedInfiniteFKRationalPaintLaw A (Measure.dirac b) =
      Measure.map (fun z=>orderedInfiniteFKRationalRead (orderedInfiniteFKPaint inside A.address (z,b)))
        (μ.prod orderedFKFairColorTape) := by
  unfold orderedInfiniteFKRationalPaintLaw
  rw [Measure.prod_dirac,Measure.map_map
    (orderedInfiniteFKRationalRead_measurable.comp (orderedInfiniteFKPaint_measurable A))
    measurable_prodMk_right]
  rfl

def orderedFKRationalObservation (S : Finset OrderedRationalFKPoint) (i : S) : OrderedContinuumFKPoint :=
  orderedRationalFKPoint_real i.val

theorem orderedInfiniteFKRationalPaintLaw_allTrue [IsProbabilityMeasure μ]
    (A : OrderedInfiniteFKColorAddresses μ inside) (ρ : Measure Bool) [IsProbabilityMeasure ρ]
    (S : Finset OrderedRationalFKPoint) :
    (orderedInfiniteFKRationalPaintLaw A ρ).real (orderedPositiveRationalCylinder S) =
      ∫ w,orderedFKColorTrace_allTrue ρ (orderedInfiniteFKColorTrace (inside:=inside) (orderedFKRationalObservation S) w) ∂μ := by
  let D := orderedPositiveRationalCylinder S
  let paint := orderedInfiniteFKRationalRead∘orderedInfiniteFKPaint inside A.address
  let E := (MeasurableEquiv.prodAssoc : (G×(ℕ→Bool))×Bool ≃ᵐ G×((ℕ→Bool)×Bool))
  let f (z : G×((ℕ→Bool)×Bool)) := D.indicator (1 : OrderedGlobalRationalPath→ℝ) (paint (E.symm z))
  have hD : MeasurableSet D := orderedPositiveRationalCylinder_measurable S
  have hInd : Measurable (D.indicator (1 : OrderedGlobalRationalPath→ℝ)) := measurable_const.indicator hD
  have hPaint : Measurable paint :=
    orderedInfiniteFKRationalRead_measurable.comp (orderedInfiniteFKPaint_measurable A)
  have hf : Measurable f := hInd.comp (hPaint.comp E.symm.measurable)
  have hBound (z : G×((ℕ→Bool)×Bool)) : ‖f z‖≤(1:ℝ) := by
    unfold f
    by_cases h : paint (E.symm z)∈D <;> simp [h]
  let ν := orderedFKFairColorTape.prod ρ
  have hInt : Integrable f (μ.prod ν) :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hBound)
  rw [←integral_indicator_one hD]
  change (∫ X,D.indicator 1 X ∂Measure.map paint ((μ.prod orderedFKFairColorTape).prod ρ))=_
  rw [integral_map hPaint.aemeasurable hInd.aestronglyMeasurable]
  have H := (measurePreserving_prodAssoc μ orderedFKFairColorTape ρ).integral_comp' f
  change (∫ z,f (E z) ∂(μ.prod orderedFKFairColorTape).prod ρ)=∫ z,f z ∂μ.prod ν at H
  simp only [f,MeasurableEquiv.symm_apply_apply] at H
  rw [H,integral_prod _ hInt]
  apply integral_congr_ae
  filter_upwards [orderedInfiniteFKColorTrace_freeLabels_card A (orderedFKRationalObservation S)] with w hCard
  let J := (Finset.univ.filter (fun i : S=>w∉orderedContinuumFKUnbounded inside (orderedFKRationalObservation S i))).image
    (fun i=>A.address w (orderedFKRationalObservation S i))
  let Hit := ∃ i : S, w∈orderedContinuumFKUnbounded inside (orderedFKRationalObservation S i)
  let B : Set Bool := if Hit then {true} else Set.univ
  let C := (orderedPositiveRationalCylinder J) ×ˢ B
  have hB : MeasurableSet B := by unfold B; split <;> simp
  have hC : MeasurableSet C := (orderedPositiveRationalCylinder_measurable J).prod hB
  have hMC (z : (ℕ→Bool)×Bool) : paint ((w,z.1),z.2)∈D ↔ z∈C := by
    change (∀ p∈S,paint ((w,z.1),z.2) p=true) ↔ _
    have hLocal : (∀ p∈S,paint ((w,z.1),z.2) p=true) ↔
        ∀ i : S, (if w∈orderedContinuumFKUnbounded inside (orderedFKRationalObservation S i)
          then z.2 else z.1 (A.address w (orderedFKRationalObservation S i)))=true := by
      exact ⟨fun H i=>H i.val i.property,fun H p hp=>H ⟨p,hp⟩⟩
    rw [hLocal]
    change _ ↔ (∀ j∈J,z.1 j=true) ∧ z.2∈B
    constructor
    · intro H
      constructor
      · intro j hj
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
        simpa only [ite_eq_right (Finset.mem_filter.mp hi).2] using H i
      · by_cases hh : Hit
        · obtain ⟨i,hi⟩ := hh
          have hb : z.2=true := by simpa only [ite_eq_left hi] using H i
          simp [B,show Hit from ⟨i,hi⟩,hb]
        · simp [B,hh]
    · rintro ⟨ht,hb⟩ i
      by_cases hi : w∈orderedContinuumFKUnbounded inside (orderedFKRationalObservation S i)
      · rw [ite_eq_left hi]
        simpa [B,show Hit from ⟨i,hi⟩] using hb
      · rw [ite_eq_right hi]
        exact ht _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
  have hSection (z : (ℕ→Bool)×Bool) : f (w,z)=C.indicator (1 : (ℕ→Bool)×Bool→ℝ) z := by
    have hz : E.symm (w,z)=((w,z.1),z.2) := rfl
    simp only [f,hz,Set.indicator,hMC,Pi.one_apply]
  simp_rw [hSection]
  rw [integral_indicator_one hC,measureReal_def,Measure.prod_prod,orderedFKFairTape_allTrue,
    ENNReal.toReal_mul,ENNReal.toReal_pow]
  rw [orderedFKColorTrace_allTrue,hCard]
  have hh : (∃ i, (orderedInfiniteFKColorTrace (inside:=inside) (orderedFKRationalObservation S) w).2 i=true) ↔ Hit := by
    unfold orderedInfiniteFKColorTrace Hit
    constructor
    · rintro ⟨i,hi⟩
      by_cases h : w∈orderedContinuumFKUnbounded inside (orderedFKRationalObservation S i)
      · exact ⟨i,h⟩
      · simp [h] at hi
    · rintro ⟨i,hi⟩
      exact ⟨i,by simp [hi]⟩
  by_cases h : Hit
  · have h' := hh.mpr h
    simp [B,h,h',J,measureReal_def]
  · have h' : ¬ (∃ i, (orderedInfiniteFKColorTrace (inside:=inside) (orderedFKRationalObservation S) w).2 i=true) :=
      fun H=>h (hh.mp H)
    rw [ite_eq_right h',show B=Set.univ by simp only [B,ite_eq_right h],measure_univ]
    norm_num [J]


/-- Finite partition laws need only converge atomwise. No joint
realization of the radius sequence and no weak convergence on the
entire infinite marked geometry is used. -/
theorem orderedFKColorTrace_allTrue_tendsto
    [Fintype I] (ρ : Measure Bool)
    (τs : ℕ→Measure (OrderedFKColorTrace I)) (τ : Measure (OrderedFKColorTrace I))
    [∀ n,IsFiniteMeasure (τs n)] [IsFiniteMeasure τ]
    (h : ∀ c,Tendsto (fun n=>(τs n).real {c}) atTop (𝓝 (τ.real {c}))) :
    Tendsto (fun n=>∫ c,orderedFKColorTrace_allTrue ρ c ∂τs n) atTop
      (𝓝 (∫ c,orderedFKColorTrace_allTrue ρ c ∂τ)) := by
  classical
  simp_rw [integral_fintype Integrable.of_finite,smul_eq_mul]
  exact tendsto_finsetSum _ (fun c _=>(h c).mul_const _)

/-- Finite marked spin--FK registration, on a fixed rational list of
observations. The finite laws of the pair bits and boundary-hit flags
are primitive here, not presumed equal to the infinite tape law. -/
structure OrderedFKFiniteTraceRegistration
    (phase : ℕ→Measure OrderedGlobalRationalPath) (ρ : Measure Bool)
    (τs : (S : Finset OrderedRationalFKPoint)→ℕ→Measure (OrderedFKColorTrace S)) : Prop where
  finite_probability : ∀ S n,IsProbabilityMeasure (τs S n)
  allTrue_eq : ∀ S,∀ᶠ n in atTop,
    (phase n).real (orderedPositiveRationalCylinder S) =
      ∫ c,orderedFKColorTrace_allTrue ρ c ∂τs S n

theorem orderedOrdinaryPhase_eq_infiniteFKRationalPaintLaw
    [IsProbabilityMeasure μ] (A : OrderedInfiniteFKColorAddresses μ inside)
    (ρ : Measure Bool) [IsProbabilityMeasure ρ]
    (phase : ℕ→Measure OrderedGlobalRationalPath)
    (lim : Measure OrderedGlobalRationalPath) [IsProbabilityMeasure lim]
    (hLim : OrderedMultitimeCylinderConvergence phase lim)
    (τs : (S : Finset OrderedRationalFKPoint)→ℕ→Measure (OrderedFKColorTrace S))
    (hReg : OrderedFKFiniteTraceRegistration phase ρ τs)
    (hm : ∀ p q : OrderedRationalFKPoint,MeasurableSet
      (orderedContinuumFKReached inside (orderedRationalFKPoint_real p) (orderedRationalFKPoint_real q)))
    (hTrace : ∀ (S : Finset OrderedRationalFKPoint) (c : OrderedFKColorTrace S),
      Tendsto (fun n=>(τs S n).real {c}) atTop
        (𝓝 ((μ.map (orderedInfiniteFKColorTrace (inside:=inside) (orderedFKRationalObservation S))).real {c}))) :
    lim=orderedInfiniteFKRationalPaintLaw A ρ := by
  apply orderedPositiveRationalCylinders_ext
  intro S
  let T := orderedInfiniteFKColorTrace (inside:=inside) (orderedFKRationalObservation S)
  have hT : Measurable T := orderedInfiniteFKColorTrace_measurable A (orderedFKRationalObservation S) (fun i j=>hm i.val j.val)
  let _ (n : ℕ) : IsProbabilityMeasure (τs S n) := hReg.finite_probability S n
  let _ : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have F := orderedFKColorTrace_allTrue_tendsto ρ (τs S) (μ.map T) (hTrace S)
  rw [integral_map hT.aemeasurable
    (measurable_of_countable (orderedFKColorTrace_allTrue ρ)).aestronglyMeasurable,
    ←orderedInfiniteFKRationalPaintLaw_allTrue A ρ S] at F
  exact tendsto_nhds_unique (orderedPositiveRationalCylinder_tendsto phase lim hLim S)
    (F.congr' ((hReg.allTrue_eq S).mono (fun _ hn=>hn.symm)))


/-- Erase the record of an unbounded/halo class, retaining it as one
ordinary partition block. Mixed flags cannot be joined. -/
def orderedFKColorTrace_eraseFlags (P : OrderedFKColorTrace I) : OrderedFKColorTrace I :=
  (fun i j=>if P.2 i=true then P.2 j else if P.2 j=true then false else P.1 i j,
    fun _=>false)

theorem orderedFKColorTrace_eraseFlags_allTrue [Fintype I] (P : OrderedFKColorTrace I) :
    orderedFKColorTrace_allTrue orderedFKFairBitLaw (orderedFKColorTrace_eraseFlags P) =
      orderedFKColorTrace_allTrue orderedFKFairBitLaw P := by
  let F := orderedFKColorTrace_freeLabels P
  let T := orderedFKColorTrace_freeLabels (orderedFKColorTrace_eraseFlags P)
  have hCount : T=if ∃ i,P.2 i=true then insert P.2 F else F := by
    ext r
    unfold T orderedFKColorTrace_freeLabels orderedFKColorTrace_eraseFlags
    dsimp only
    have hFull : Finset.univ.filter (fun _ : I=>false=false)=Finset.univ := by simp
    rw [hFull]
    by_cases h : ∃ i,P.2 i=true
    · rw [ite_eq_left h,Finset.mem_insert]
      constructor
      · intro hr
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
        by_cases hi : P.2 i=true
        · exact .inl (by funext j; simp [hi])
        · exact .inr (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
            cases c : P.2 i <;> simp_all⟩,by funext j; cases hj : P.2 j <;> simp [hi]⟩)
      · rintro (rfl|hr)
        · obtain ⟨i,hi⟩ := h
          exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by funext j; simp [hi]⟩
        · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
          have hi' := (Finset.mem_filter.mp hi).2
          exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by
            funext j
            cases hj : P.2 j <;> simp [hi']⟩
    · rw [ite_eq_right h]
      have hfalse (i : I) : P.2 i=false := by
        cases he : P.2 i
        · rfl
        · exact False.elim (h ⟨i,he⟩)
      simp [F,orderedFKColorTrace_freeLabels,hfalse]
  have hNoMem (hh : ∃ i,P.2 i=true) : P.2∉F := by
    intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    obtain ⟨j,hj⟩ := hh
    have H := congrFun he j
    simp [hj] at H
  have hHalf : orderedFKFairBitLaw.real {true}=(2:ℝ)⁻¹ := by
    rw [measureReal_def,orderedFKFairBit_true]
    norm_num
  unfold orderedFKColorTrace_allTrue
  simp only [orderedFKColorTrace_eraseFlags,Bool.false_eq_true,exists_false,ite_false,mul_one]
  change ((2:ℝ)⁻¹)^T.card = ((2:ℝ)⁻¹)^F.card *
    (if ∃ i,P.2 i=true then orderedFKFairBitLaw.real {true} else 1)
  rw [hCount]
  by_cases h : ∃ i,P.2 i=true
  · rw [ite_eq_left h,ite_eq_left h,Finset.card_insert_of_notMem (hNoMem h),pow_succ,hHalf]
  · simp [h]

theorem orderedInfiniteFKColorTrace_eraseFlags_eq_intrinsic
    (A : OrderedInfiniteFKColorAddresses μ inside) (obs : I→OrderedContinuumFKPoint)
    (hEquiv : ∀ᵐ w ∂μ, OrderedFKReachedEquivalence inside w) :
    ∀ᵐ w ∂μ, orderedFKColorTrace_eraseFlags (orderedInfiniteFKColorTrace (inside:=inside) obs w) =
      ((orderedInfiniteFKColorTrace (inside:=inside) obs w).1,fun _=>false) := by
  filter_upwards [hEquiv,A.at_most_one_unbounded] with w heq hOne
  apply Prod.ext
  swap
  · rfl
  funext i j
  have htr {p q : OrderedContinuumFKPoint}
      (hp : w∈orderedContinuumFKUnbounded inside p)
      (h : w∈orderedContinuumFKReached inside q p) : w∈orderedContinuumFKUnbounded inside q := by
    intro n
    obtain ⟨z,hz,hp'⟩ := hp n
    exact ⟨z,hz,heq.trans h hp'⟩
  unfold orderedFKColorTrace_eraseFlags orderedInfiniteFKColorTrace
  by_cases hi : w∈orderedContinuumFKUnbounded inside (obs i)
  · by_cases hj : w∈orderedContinuumFKUnbounded inside (obs j)
    · simp [hi,hj,hOne _ _ hi hj]
    · have h : w∉orderedContinuumFKReached inside (obs i) (obs j) :=
        fun h=>hj (htr hi (heq.symm h))
      simp [hi,hj,h]
  · by_cases hj : w∈orderedContinuumFKUnbounded inside (obs j)
    · have h : w∉orderedContinuumFKReached inside (obs i) (obs j) :=
        fun h=>hi (htr hj h)
      simp [hi,hj,h]
    · simp [hi,hj]

/-- Free boundary only needs the intrinsic finite observation
partition to converge. A finite free system has no wired halo flag.
The unique infinite cluster is retained as one unconstrained fair
color rather than treated as a marked boundary block. -/
theorem orderedOrdinaryFreePhase_eq_infiniteFKRationalPaintLaw
    [IsProbabilityMeasure μ] (A : OrderedInfiniteFKColorAddresses μ inside)
    (phase : ℕ→Measure OrderedGlobalRationalPath)
    (lim : Measure OrderedGlobalRationalPath) [IsProbabilityMeasure lim]
    (hLim : OrderedMultitimeCylinderConvergence phase lim)
    (τs : (S : Finset OrderedRationalFKPoint)→ℕ→Measure (OrderedFKColorTrace S))
    (hReg : OrderedFKFiniteTraceRegistration phase orderedFKFairBitLaw τs)
    (hm : ∀ p q : OrderedRationalFKPoint,MeasurableSet
      (orderedContinuumFKReached inside (orderedRationalFKPoint_real p) (orderedRationalFKPoint_real q)))
    (hEquiv : ∀ᵐ w ∂μ, OrderedFKReachedEquivalence inside w)
    (hTrace : ∀ (S : Finset OrderedRationalFKPoint) (c : OrderedFKColorTrace S),
      Tendsto (fun n=>(τs S n).real {c}) atTop
        (𝓝 ((μ.map (fun w=>((orderedInfiniteFKColorTrace (inside:=inside) (orderedFKRationalObservation S) w).1,
          fun _=>false))).real {c}))) :
    lim=orderedInfiniteFKRationalPaintLaw A orderedFKFairBitLaw := by
  apply orderedPositiveRationalCylinders_ext
  intro S
  let T := orderedInfiniteFKColorTrace (inside:=inside) (orderedFKRationalObservation S)
  let U (w : G) : OrderedFKColorTrace S := ((T w).1,fun _=>false)
  have hT : Measurable T := orderedInfiniteFKColorTrace_measurable A (orderedFKRationalObservation S) (fun i j=>hm i.val j.val)
  have hU : Measurable U := (measurable_fst.comp hT).prodMk measurable_const
  let _ (n : ℕ) : IsProbabilityMeasure (τs S n) := hReg.finite_probability S n
  let _ : IsProbabilityMeasure (μ.map U) := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have F := orderedFKColorTrace_allTrue_tendsto orderedFKFairBitLaw (τs S) (μ.map U) (hTrace S)
  rw [integral_map hU.aemeasurable
    (measurable_of_countable (orderedFKColorTrace_allTrue orderedFKFairBitLaw)).aestronglyMeasurable] at F
  have hInt : (∫ w,orderedFKColorTrace_allTrue orderedFKFairBitLaw (U w) ∂μ)=
      ∫ w,orderedFKColorTrace_allTrue orderedFKFairBitLaw (T w) ∂μ := by
    apply integral_congr_ae
    filter_upwards [orderedInfiniteFKColorTrace_eraseFlags_eq_intrinsic A (orderedFKRationalObservation S) hEquiv] with w hw
    rw [show U w=orderedFKColorTrace_eraseFlags (T w) from hw.symm]
    exact orderedFKColorTrace_eraseFlags_allTrue (T w)
  rw [hInt,←orderedInfiniteFKRationalPaintLaw_allTrue A orderedFKFairBitLaw S] at F
  exact tendsto_nhds_unique (orderedPositiveRationalCylinder_tendsto phase lim hLim S)
    (F.congr' ((hReg.allTrue_eq S).mono (fun _ hn=>hn.symm)))

end TFIMCKG
