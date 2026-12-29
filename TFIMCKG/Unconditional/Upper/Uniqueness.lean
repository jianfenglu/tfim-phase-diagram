module
public import TFIMCKG.Unconditional.Upper.Arms
public import TFIMCKG.OrderedNativeFromBGMovingWired
public import TFIMCKG.OrderedFKAmbientRationalRod

/-! # Simultaneous uniqueness of the unbounded continuum cluster

The countable intersection is taken over rational pairs only. On the
common simple carrier, every time on a rod is connected to a rational
representative and unboundedness transfers along that connection. -/

@[expose] public noncomputable section
namespace TFIMCKG.Upper
open Filter MeasureTheory Set
open scoped Classical Topology

private theorem unbounded_transfer (z : OrderedFKAmbientDyadicCode)
    {p q : OrderedContinuumFKPoint}
    (h : z ∈ orderedContinuumFKReached orderedFKAmbientInsideConnection p q)
    (hp : z ∈ orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p) :
    z ∈ orderedContinuumFKUnbounded orderedFKAmbientInsideConnection q := by
  have he := orderedFKAmbientReached_equivalence z
  intro n
  obtain ⟨r,hr,hpr⟩ := hp n
  exact ⟨r,hr,he.trans (he.symm h) hpr⟩

private theorem simultaneous (μ : Measure OrderedFKAmbientDyadicCode)
    (hs : ∀ᵐ z ∂μ, OrderedFKAmbientSimpleDecoded z)
    (h : ∀ p q : OrderedRationalFKPoint, ∀ᵐ z ∂μ,
      z ∈ orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedRationalFKPoint_real p) →
      z ∈ orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedRationalFKPoint_real q) →
      z ∈ orderedContinuumFKReached orderedFKAmbientInsideConnection
        (orderedRationalFKPoint_real p) (orderedRationalFKPoint_real q)) :
    ∀ᵐ z ∂μ, ∀ p q,
      z ∈ orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p →
      z ∈ orderedContinuumFKUnbounded orderedFKAmbientInsideConnection q →
      z ∈ orderedContinuumFKReached orderedFKAmbientInsideConnection p q := by
  let _ := orderedRationalFKPoint_countable
  filter_upwards [hs, ae_all_iff.mpr (fun p => ae_all_iff.mpr (h p))] with z hsz hz p q hp hq
  have he := orderedFKAmbientReached_equivalence z
  have hr := orderedFKAmbientSameSiteRational_of_simpleDecoded z hsz
  obtain ⟨s,hs⟩ := hr p
  obtain ⟨t,ht⟩ := hr q
  have hst := hz (p.1,s) (q.1,t) (unbounded_transfer z hs hp) (unbounded_transfer z ht hq)
  exact he.trans (he.trans hs hst) (he.symm ht)

/-- The uniqueness field of the native comparison for a common law at
positive coupling, conditional only on the indicated limit statements. -/
theorem uniqueness_of_inputs (K g : ℝ) (hK : 0 < K) (hg : 0 < g)
    (ν : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hFree : OrderedMultitimeCylinderConvergence
      (fun R => orderedFKAmbientFreeDyadicLaw R K hK.le g hg) ν)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK.le g hg ν)
    (hUpper : ∀ (b : ℕ) (p q : OrderedContinuumFKPoint) (x y : ∀ n : ℕ, Site (2*(b+n)+1)),
      (∀ n, orderedCenteredPhysicalSite (b+n) (x n) = p.1) →
      (∀ n, orderedCenteredPhysicalSite (b+n) (y n) = q.1) →
      Tendsto (fun n => (orderedFKAmbientWiredShellDyadicLaw (b+n) K hK.le g hg).real
        (orderedFKAmbientHaloUpperPair (b+n) p q (x n) (y n))) atTop
        (𝓝 ((ν : Measure OrderedFKAmbientDyadicCode).real
          (orderedContinuumFKReached orderedFKAmbientInsideConnection p q)))) :
    ∀ᵐ z ∂(ν : Measure OrderedFKAmbientDyadicCode), ∀ p q,
      z ∈ orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p →
      z ∈ orderedContinuumFKUnbounded orderedFKAmbientInsideConnection q →
      z ∈ orderedContinuumFKReached orderedFKAmbientInsideConnection p q := by
  apply simultaneous _ (orderedFKAmbientNativeDecoded_of_limit K g hK.le hg ν hFree)
  intro u v
  let p := orderedRationalFKPoint_real u
  let q := orderedRationalFKPoint_real v
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    ((orderedFKAmbientPoint_eventually_fits p).and (orderedFKAmbientPoint_eventually_fits q))
  choose x hx using fun n => (hb (b+n) (Nat.le_add_right b n)).1
  choose y hy using fun n => (hb (b+n) (Nat.le_add_right b n)).2
  exact fixed_pair_of_inputs K g hK.le hg ν hBG b p q x y hx hy (hUpper b p q x y hx hy)

end TFIMCKG.Upper
