module
public import TFIMCKG.OrderedAxialBornDomainLimit
public import TFIMCKG.OrderedAnnulusSeamRateLimit
public import Mathlib.MeasureTheory.Measure.Continuity

/-! Ordered axial floor from a named infinite free FK law and local
finite-box approximation. The FK pair lower bound is derived, not
supplied. External inputs are the one-point percolation density,
uniqueness, FKG, and weak local convergence on fixed-window paths.

Reference: Björnberg and Grimmett, arXiv:0901.0328v2, Remark 6.1,
(6.4)–(6.6); see manuscript §3.2 for the strict-ordered seed.
The actual construction of the infinite FK probability is not asserted
by this module. Timing is the principal chart of the unit circle. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology

variable {Ω : Type*}

abbrev OrderedContinuumFKPoint := (ℤ×ℤ) × Set.Ico (0:ℝ) 1

def orderedContinuumFKSeam (r : ℕ) : OrderedContinuumFKPoint :=
  ((r,0),⟨0,by norm_num⟩)

def orderedContinuumFKReached (inside : ℕ→OrderedContinuumFKPoint→OrderedContinuumFKPoint→Set Ω)
    (x y : OrderedContinuumFKPoint) : Set Ω := ⋃ R : ℕ, inside R x y

def orderedContinuumFKUnbounded (inside : ℕ→OrderedContinuumFKPoint→OrderedContinuumFKPoint→Set Ω)
    (x : OrderedContinuumFKPoint) : Set Ω :=
  {ω | ∀ n : ℕ, ∃ y : OrderedContinuumFKPoint,
    n < max y.1.1.natAbs y.1.2.natAbs ∧ ω ∈ orderedContinuumFKReached inside x y}

/-- Literal continuum finite free seam rate, using the normalized mark
law and path connectivity, not an infinite pair probability. -/
def orderedFiniteFreeAxialSeamRate (v g : ℝ) (hv : 0≤v) (hg : 0<g) (r N : ℕ) : ℝ := by
  let L := 2*(r+N)+1
  letI : Nonempty (Site L) := ⟨criticalBoxCenter (r+N)⟩
  letI : MeasurableSpace (SpinSpatialBond L .free ⊕ Site L) := ⊤
  letI : MeasurableSingletonClass (SpinSpatialBond L .free ⊕ Site L) := ⟨fun _ => trivial⟩
  exact orderedAnnulusPlainSeamRate (@spinSpatialSrc L .free) (@spinSpatialDst L .free)
    (fun _ => v) g (fun _ => hv) hg.le (criticalBoxCenter (r+N))
    (orderedCenteredAxialTarget (r+N) r (Nat.le_add_right r N))

private theorem orderedFreeMeshSeam_eq_physical (L M : ℕ) (v g : ℝ) (x y : Site L) :
    orderedAnnulusMeshSeamRate (@spinSpatialSrc L .free) (@spinSpatialDst L .free)
      (fun _ => v) g x y M =
    fkFreeAverage (@fkTrotterSrc L M .free) fkTrotterDst (fkTrotterCoupling v g)
      (fun w => if fkIntrinsicConnected fkTrotterSrc fkTrotterDst w (x,0) (y,0) then 1 else 0) := by
  unfold orderedAnnulusMeshSeamRate
  rw [orderedFKWeightedEvent_eq_average]
  have hS : graphFKSrc (M:=M) (@spinSpatialSrc L .free) = fkTrotterSrc := by
    funext e
    rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl
  have hD : graphFKDst (M:=M) (@spinSpatialDst L .free) = fkTrotterDst := by
    funext e
    rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl
  have hJ : graphFKCoupling (V:=Site L) (E:=SpinSpatialBond L .free) M (fun _ => v) g =
      fkTrotterCoupling v g := by
    funext e
    rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl
  rw [hS,hD,hJ]

private theorem orderedFreePlainSeam_eq_Born (L : ℕ) (v g : ℝ) (hv : 0≤v) (hg : 0<g)
    (x y : Site L) :
    letI : Nonempty (Site L) := ⟨x⟩
    letI : MeasurableSpace (SpinSpatialBond L .free ⊕ Site L) := ⊤
    letI : MeasurableSingletonClass (SpinSpatialBond L .free ⊕ Site L) := ⟨fun _ => trivial⟩
    orderedAnnulusPlainSeamRate (@spinSpatialSrc L .free) (@spinSpatialDst L .free)
      (fun _ => v) g (fun _ => hv) hg.le x y = criticalBornCorrelation L .free v g x y := by
  letI : Nonempty (Site L) := ⟨x⟩
  letI : MeasurableSpace (SpinSpatialBond L .free ⊕ Site L) := ⊤
  letI : MeasurableSingletonClass (SpinSpatialBond L .free ⊕ Site L) := ⟨fun _ => trivial⟩
  have h₁ := orderedAnnulusMeshSeamRate_tendsto (@spinSpatialSrc L .free) (@spinSpatialDst L .free)
    (fun _ => v) (fun _ => hv) g hg x y
  have h₂ := fkTrotterSameTimeConnection_tendsto L .free v g hg x y
  exact tendsto_nhds_unique h₁ (h₂.congr (fun M => (orderedFreeMeshSeam_eq_physical L M v g x y).symm))

theorem orderedFiniteFreeAxialSeamRate_eq_Born (v g : ℝ) (hv : 0≤v) (hg : 0<g)
    (r N : ℕ) :
    orderedFiniteFreeAxialSeamRate v g hv hg r N = orderedAxialFiniteBorn v g r N := by
  exact orderedFreePlainSeam_eq_Born (2*(r+N)+1) v g hv hg (criticalBoxCenter (r+N))
    (orderedCenteredAxialTarget (r+N) r (Nat.le_add_right r N))

section InfiniteFree
variable [MeasurableSpace Ω]

/-- The common sample representation has intrinsic paths inside each
centered B_R, increasing in R. The finite laws are realized on that same
cylinder space, and local approximation is only tested on a *fixed*
B_R event. The full-box probability under a finite law is identified with
the actual normalized finite continuum marked seam probability. -/
structure OrderedInfiniteFreeAxialFK
    (v g : ℝ) (hv : 0≤v) (hg : 0<g) (μ : Measure Ω) (a : ℝ) where
  inside : ℕ→OrderedContinuumFKPoint→OrderedContinuumFKPoint→Set Ω
  inside_mono : ∀ x y, Monotone (fun R => inside R x y)
  finite : ℕ→ℕ→Measure Ω
  finite_probability : ∀ r N, IsProbabilityMeasure (finite r N)
  finite_seam : ∀ r N, (finite r N).real
      (inside (r+N) (orderedContinuumFKSeam 0) (orderedContinuumFKSeam r)) =
      orderedFiniteFreeAxialSeamRate v g hv hg r N
  local_approx : ∀ r R, Tendsto (fun N => (finite r N).real
      (inside R (orderedContinuumFKSeam 0) (orderedContinuumFKSeam r))) atTop
      (𝓝 (μ.real (inside R (orderedContinuumFKSeam 0) (orderedContinuumFKSeam r))))
  percolation_density : a≤μ.real (orderedContinuumFKUnbounded inside (orderedContinuumFKSeam 0))
  percolation_translation : ∀ r,
    μ.real (orderedContinuumFKUnbounded inside (orderedContinuumFKSeam r)) =
    μ.real (orderedContinuumFKUnbounded inside (orderedContinuumFKSeam 0))
  uniqueness : ∀ᵐ ω ∂μ, ∀ x y : OrderedContinuumFKPoint,
    ω∈orderedContinuumFKUnbounded inside x → ω∈orderedContinuumFKUnbounded inside y →
    ω∈orderedContinuumFKReached inside x y
  fkg_unbounded : ∀ x y : OrderedContinuumFKPoint,
    (μ.real (orderedContinuumFKUnbounded inside x))*(μ.real (orderedContinuumFKUnbounded inside y)) ≤
      μ.real (orderedContinuumFKUnbounded inside x ∩ orderedContinuumFKUnbounded inside y)

theorem orderedAxialBornLimitLower_of_infinite_free_FK
    (v g a : ℝ) (hv : 0≤v) (hg : 0<g) (ha : 0≤a)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : OrderedInfiniteFreeAxialFK v g hv hg μ a) :
    OrderedAxialBornLimitLower v g (a^2) := by
  intro r _
  have hb := orderedAxialFiniteBorn_tendsto v g hv hg r
  refine ⟨orderedAxialBornLimit v g r,?_,hb⟩
  let x := orderedContinuumFKSeam 0
  let y := orderedContinuumFKSeam r
  let C (R : ℕ) := F.inside R x y
  have hC (R : ℕ) : μ.real (C R)≤orderedAxialBornLimit v g r := by
    apply le_of_tendsto_of_tendsto (F.local_approx r R) hb
    filter_upwards [eventually_ge_atTop R] with N hN
    letI := F.finite_probability r N
    calc
      _ ≤ (F.finite r N).real (C (r+N)) :=
        measureReal_mono (F.inside_mono x y (hN.trans (Nat.le_add_left N r)))
      _ = _ := (F.finite_seam r N).trans (orderedFiniteFreeAxialSeamRate_eq_Born v g hv hg r N)
  have hUnion : Tendsto (fun R => μ.real (C R)) atTop
      (𝓝 (μ.real (orderedContinuumFKReached F.inside x y))) := by
    apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)).mpr
    exact tendsto_measure_iUnion_atTop (μ:=μ) (F.inside_mono x y)
  have hp : μ.real (orderedContinuumFKReached F.inside x y) ≤ orderedAxialBornLimit v g r :=
    le_of_tendsto_of_tendsto' hUnion tendsto_const_nhds hC
  have hsubset :
      (orderedContinuumFKUnbounded F.inside x ∩ orderedContinuumFKUnbounded F.inside y)
        ≤ᵐ[μ] orderedContinuumFKReached F.inside x y := by
    filter_upwards [F.uniqueness] with ω hω hC
    exact hω x y hC.1 hC.2
  have hm : a≤μ.real (orderedContinuumFKUnbounded F.inside y) :=
    (F.percolation_translation r).symm ▸ F.percolation_density
  calc
    a^2 ≤ (μ.real (orderedContinuumFKUnbounded F.inside x))*
        (μ.real (orderedContinuumFKUnbounded F.inside y)) := by
      rw [pow_two]
      exact mul_le_mul F.percolation_density hm ha measureReal_nonneg
    _ ≤ μ.real (orderedContinuumFKUnbounded F.inside x ∩ orderedContinuumFKUnbounded F.inside y) :=
      F.fkg_unbounded x y
    _ ≤ μ.real (orderedContinuumFKReached F.inside x y) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsubset)
    _ ≤ _ := hp

end InfiniteFree
end TFIMCKG
