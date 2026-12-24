module
public import TFIMCKG.OrderedFKAmbientHaloMovingTrace
public import TFIMCKG.OrderedFKAmbientHaloUnbounded
public import TFIMCKG.OrderedFKAmbientWiredPaintConsumer

/-! Glue the moving literal shell word to the already checked finite
native plus masked-trace receiver on one and the same common law.
Only the finite shell-to-collapsed-ghost calibration is left as a
separate discrete identity; it is not a limiting or paint hypothesis. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical NNReal ENNReal Topology

def orderedFKHaloWordMask {I : Type} (w : OrderedFKHaloTraceIndex I→Bool) : OrderedFKColorTrace I :=
  orderedFKMovingMaskedTrace (fun i j=>w (.inl (i,j)),fun i=>w (.inr i))

def OrderedFKAmbientFiniteMaskedShellCalibration
    (v : ℝ) (hv : 0≤v) (g : ℝ≥0) (hg : 0<(g:ℝ)) : Prop :=
  ∀ (S : Finset OrderedRationalFKPoint) (c : OrderedFKColorTrace S), ∀ᶠ R in atTop,
    ((orderedFKAmbientFinitePlusTraceLaw v hv g hg S R).map orderedFKMovingMaskedTrace).real {c} =
      (orderedFKAmbientWiredShellDyadicLaw R v hv (g:ℝ) hg).real
        (orderedFKEventWordSet (orderedFKAmbientHaloTraceFamily R
          (orderedFKRationalObservation S) (fun i=>orderedFKAmbientObservationSite R i.val))
          (orderedFKHaloWordMask ⁻¹' {c}))

theorem orderedFKAmbientHaloLimitFlag_native_ae
    (μ : Measure OrderedFKAmbientDyadicCode)
    (hSupp : ∀ᵐ C ∂μ,OrderedFKAmbientSimpleDecoded C)
    (b : ℕ) (S : Finset OrderedRationalFKPoint) (x : ∀ n : ℕ,S→Site (2*(b+n)+1))
    (hx : ∀ n i,orderedCenteredPhysicalSite (b+n) (x n i)=(orderedFKRationalObservation S i).1)
    (i : S) :
    orderedFKAmbientHaloLimitTraceFamily b (orderedFKRationalObservation S) x (.inr i)
      =ᵐ[μ] orderedRationalFKUnbounded orderedFKAmbientInsideConnection (orderedFKRationalObservation S i) := by
  filter_upwards [hSupp] with C hC
  have h := orderedFKAmbientHalo_interHit_iff_unbounded b (orderedFKRationalObservation S i)
    (fun n=>x n i) (fun n=>hx n i) C hC
  have h' := orderedRationalFKUnbounded_mem_iff orderedFKAmbientInsideConnection
    (orderedFKAmbientReached_equivalence C)
    (orderedFKAmbientSameSiteRational_of_simpleDecoded C hC) (orderedFKRationalObservation S i)
  exact propext (h.trans h'.symm)

theorem orderedFKAmbientHaloLimitMaskedAtom_eq_native
    (μ : Measure OrderedFKAmbientDyadicCode)
    (hSupp : ∀ᵐ C ∂μ,OrderedFKAmbientSimpleDecoded C)
    (b : ℕ) (S : Finset OrderedRationalFKPoint) (x : ∀ n : ℕ,S→Site (2*(b+n)+1))
    (hx : ∀ n i,orderedCenteredPhysicalSite (b+n) (x n i)=(orderedFKRationalObservation S i).1)
    (c : OrderedFKColorTrace S) :
    μ.real (orderedFKEventWordSet (orderedFKAmbientHaloLimitTraceFamily b (orderedFKRationalObservation S) x)
      (orderedFKHaloWordMask ⁻¹' {c})) =
    (μ.map (orderedFKAmbientWallMaskedTrace (fun p=>orderedRationalFKUnbounded
      orderedFKAmbientInsideConnection (orderedRationalFKPoint_real p)) S)).real {c} := by
  let H (p : OrderedRationalFKPoint) :=
    orderedRationalFKUnbounded orderedFKAmbientInsideConnection (orderedRationalFKPoint_real p)
  let F := orderedFKAmbientWallMaskedTrace H S
  have hH (i : S) : MeasurableSet (H i.val) :=
    orderedRationalFKUnbounded_measurable orderedFKAmbientInsideConnection
      (fun R p j=>orderedFKAmbientInsideConnection_measurable R p _) _
  have hF : Measurable F :=
    (measurable_of_countable orderedFKMovingMaskedTrace).comp
      ((measurable_fst.comp (orderedFKAmbientInfiniteFreeTrace_measurable S)).prodMk
        (Measurable.of_eval (fun i=>Measurable.ite (hH i) measurable_const measurable_const)))
  change (μ _).toReal=((μ.map F) {c}).toReal
  rw [Measure.map_apply hF (measurableSet_singleton _)]
  apply congrArg ENNReal.toReal
  apply measure_congr
  have h (i : S) := orderedFKAmbientHaloLimitFlag_native_ae μ hSupp b S x hx i
  filter_upwards [ae_all_iff.mpr h] with C hC
  have he : orderedFKHaloWordMask (orderedFKEventWord
      (orderedFKAmbientHaloLimitTraceFamily b (orderedFKRationalObservation S) x) C)=F C := by
    apply congrArg orderedFKMovingMaskedTrace
    apply Prod.ext
    · funext i j
      let Q := C∈orderedContinuumFKReached orderedFKAmbientInsideConnection
        (orderedFKRationalObservation S i) (orderedFKRationalObservation S j)
      change decide Q=(if Q then true else false)
      by_cases hQ : Q <;> simp [hQ]
    · funext i
      let Q := C∈orderedFKAmbientHaloLimitTraceFamily b (orderedFKRationalObservation S) x (.inr i)
      change decide Q=(if C∈H i.val then true else false)
      have hi : Q ↔ C∈H i.val := Iff.of_eq (hC i)
      by_cases hQ : Q
      · rw [decide_eq_true hQ,if_pos (hi.mp hQ)]
      · rw [decide_eq_false hQ,if_neg (fun h=>hQ (hi.mpr h))]
  change (orderedFKHaloWordMask (orderedFKEventWord _ C)∈({c}:Set (OrderedFKColorTrace S))) =
      (F C∈({c}:Set (OrderedFKColorTrace S)))
  rw [he]

theorem orderedFKAmbientMovingWiredTrace_from_nativeShell
    (v : ℝ) (hv : 0≤v) (g : ℝ≥0) (hg : 0<(g:ℝ))
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hBG : OrderedBGWiredDyadicPhysicalInput v hv (g:ℝ) hg μ)
    (hSupp : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C)
    (hUnique : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),∀ p q,
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p →
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection q →
      C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q)
    (hFinite : OrderedFKAmbientFiniteMaskedShellCalibration v hv g hg) :
    OrderedFKAmbientMovingWiredTraceRegistration v hv g hg μ
      (fun p=>orderedRationalFKUnbounded orderedFKAmbientInsideConnection (orderedRationalFKPoint_real p)) := by
  intro S c
  obtain ⟨b,hb⟩ := eventually_atTop.mp (orderedFiniteObservationSites_eventual S)
  let p := orderedFKRationalObservation S
  let x (n : ℕ) (i : S) := orderedFKAmbientObservationSite (b+n) i.val
  have hx (n : ℕ) (i : S) : orderedCenteredPhysicalSite (b+n) (x n i)=(p i).1 :=
    orderedFKAmbientObservationSite_registered _ _ (hb _ (Nat.le_add_right b n) i)
  have hu (i j : S) :
      ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),
        C∈orderedFKAmbientHaloLimitTraceFamily b p x (.inr i) →
        C∈orderedFKAmbientHaloLimitTraceFamily b p x (.inr j) →
        C∈orderedFKAmbientHaloLimitTraceFamily b p x (.inl (i,j)) := by
    filter_upwards [hUnique,hSupp] with C hC hS hi hj
    exact hC _ _
      ((orderedFKAmbientHalo_interHit_iff_unbounded b (p i) (fun n=>x n i) (fun n=>hx n i) C hS).mp hi)
      ((orderedFKAmbientHalo_interHit_iff_unbounded b (p j) (fun n=>x n j) (fun n=>hx n j) C hS).mp hj)
  have H := ordered_BG_movingHaloTraceWord_tendsto v (g:ℝ) hv hg μ hBG b p x hx hu
    (orderedFKHaloWordMask ⁻¹' ({c}:Set (OrderedFKColorTrace S)))
  rw [orderedFKAmbientHaloLimitMaskedAtom_eq_native μ hSupp b S x hx c] at H
  apply (tendsto_add_atTop_iff_nat b).mp
  let f (R : ℕ) := ((orderedFKAmbientFinitePlusTraceLaw v hv g hg S R).map orderedFKMovingMaskedTrace).real {c}
  change Tendsto (fun n=>f (n+b)) atTop _
  have hs : (fun n=>f (n+b))=(fun n=>f (b+n)) := by
    funext n
    exact congrArg f (Nat.add_comm n b)
  rw [hs]
  have hs' : Tendsto (fun n : ℕ=>b+n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat b
  have hL := (hFinite S c).filter_mono hs'
  refine H.congr' ?_
  filter_upwards [hL] with n hn
  exact hn.symm

end TFIMCKG
