module
public import TFIMCKG.OrderedSignedWorldlineLimit
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! One signed nearest-neighbor DLR identity produces both physical
boundary envelopes. At the lower coupling use the time-zero spin
test; at the intermediate coupling use the increasing sparse tilt
and negate the finite-minus lower comparison. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

variable {A Ω : Type*} [MeasurableSpace A] [m₀ : MeasurableSpace Ω]
variable {V E H : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [Fintype H]

structure OrderedWorldlineRawSignedRiemann
    (ν : Measure A) (path : A→V→ℝ→Bool) (s d : E→V) (collar : H→V)
    (K : ℝ) (ext : H→ℝ→Bool) where
  C : ℝ
  measMesh : ∀ M, Measurable (fun ω =>
    orderedWorldlineSignedMeshEnergy M s d collar K ext (orderedWorldlineRead path M ω))
  measEnergy : Measurable (fun ω=>orderedWorldlineSignedEnergy s d collar K (path ω) ext)
  boundMesh : ∀ M, ∀ᵐ ω ∂ν,
    |orderedWorldlineSignedMeshEnergy M s d collar K ext (orderedWorldlineRead path M ω)|≤C
  boundEnergy : ∀ᵐ ω ∂ν, |orderedWorldlineSignedEnergy s d collar K (path ω) ext|≤C
  limitEnergy : ∀ᵐ ω ∂ν,
    Tendsto (fun M=>orderedWorldlineSignedMeshEnergy M s d collar K ext
      (orderedWorldlineRead path M ω)) atTop
      (𝓝 (orderedWorldlineSignedEnergy s d collar K (path ω) ext))

structure OrderedWorldlineRawTestRiemann
    (ν : Measure A) (path : A→V→ℝ→Bool)
    (FM : (M : ℕ)→SpinConfig (GraphFKVertex V M)→ℝ) (F : A→ℝ) where
  B : ℝ
  B_nonneg : 0≤B
  measMesh : ∀ M, Measurable (fun ω=>FM M (orderedWorldlineRead path M ω))
  measTest : Measurable F
  boundMesh : ∀ M, ∀ᵐ ω ∂ν, |FM M (orderedWorldlineRead path M ω)|≤B
  limitTest : ∀ᵐ ω ∂ν, Tendsto (fun M=>FM M (orderedWorldlineRead path M ω)) atTop (𝓝 (F ω))

theorem orderedWorldlineRawSignedRiemann_tiltLimit
    (ν : Measure A) [IsProbabilityMeasure ν] (path : A→V→ℝ→Bool)
    (s d : E→V) (collar : H→V) (K : ℝ) (ext : H→ℝ→Bool)
    (FM : (M : ℕ)→SpinConfig (GraphFKVertex V M)→ℝ) (F : A→ℝ)
    (R : OrderedWorldlineRawSignedRiemann ν path s d collar K ext)
    (T : OrderedWorldlineRawTestRiemann ν path FM F) :
    Tendsto (fun M => orderedWorldlineTiltMean ν
      (fun ω=>orderedWorldlineSignedMeshEnergy M s d collar K ext (orderedWorldlineRead path M ω))
      (fun ω=>FM M (orderedWorldlineRead path M ω))) atTop
    (𝓝 (orderedWorldlineTiltMean ν (fun ω=>orderedWorldlineSignedEnergy s d collar K (path ω) ext) F)) :=
  orderedWorldlineTiltMean_tendsto ν _ _ _ _ R.C T.B T.B_nonneg R.measMesh T.measMesh
    R.measEnergy T.measTest R.boundMesh T.boundMesh R.boundEnergy R.limitEnergy T.limitTest

/-- No domination premise: the specification is only the ordinary
conditional-expectation identity with its signed normalized density
relative to independent periodic one-site worldlines. -/
def OrderedNearestNeighborWorldlineDLR
    (μ : Measure Ω) (outside : MeasurableSpace Ω)
    (ν : Measure A) (path : A→V→ℝ→Bool) (s d : E→V) (collar : H→V)
    (K : ℝ) (exterior : Ω→H→ℝ→Bool)
    (Fglobal : Ω→ℝ) (F : A→ℝ) : Prop :=
  MeasureTheory.condExp (m₀ := m₀) outside μ Fglobal =ᵐ[μ] fun w =>
    orderedWorldlineTiltMean ν (fun ω=>orderedWorldlineSignedEnergy s d collar K (path ω) (exterior w)) F

theorem orderedNearestNeighborWorldlineDLR_envelopes
    (μ : Measure Ω) (outside : MeasurableSpace Ω)
    (ν : Measure A) [IsProbabilityMeasure ν] (path : A→V→ℝ→Bool)
    (s d : E→V) (collar : H→V) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (exterior : Ω→H→ℝ→Bool) (Fglobal : Ω→ℝ)
    (FM : (M : ℕ)→SpinConfig (GraphFKVertex V M)→ℝ) (F : A→ℝ)
    (hInc : ∀ M a b,disorderedSpinOrdered a b→FM M a≤FM M b)
    (hSpec : OrderedNearestNeighborWorldlineDLR (m₀ := m₀) μ outside ν path s d collar K exterior Fglobal F)
    (Rplus : OrderedWorldlineRawSignedRiemann ν path s d collar K (fun _ _=>true))
    (Rminus : OrderedWorldlineRawSignedRiemann ν path s d collar K (fun _ _=>false))
    (T : OrderedWorldlineRawTestRiemann ν path FM F)
    (regP : OrderedWorldlineSignedMeshRegistration ν path s d collar K g (fun _ _=>true))
    (regM : OrderedWorldlineSignedMeshRegistration ν path s d collar K g (fun _ _=>false))
    (actual : ∀ᵐ w ∂μ, OrderedWorldlineSignedMeshRegistration ν path s d collar K g (exterior w) ∧
      Nonempty (OrderedWorldlineRawSignedRiemann ν path s d collar K (exterior w))) :
    ∀ᵐ w ∂μ,
      orderedWorldlineTiltMean ν
        (fun ω=>orderedWorldlineSignedEnergy s d collar K (path ω) (fun _ _=>false)) F≤
        MeasureTheory.condExp (m₀ := m₀) outside μ Fglobal w ∧
      MeasureTheory.condExp (m₀ := m₀) outside μ Fglobal w≤orderedWorldlineTiltMean ν
        (fun ω=>orderedWorldlineSignedEnergy s d collar K (path ω) (fun _ _=>true)) F := by
  unfold OrderedNearestNeighborWorldlineDLR at hSpec
  filter_upwards [hSpec,actual] with w hEq hData
  obtain ⟨reg,⟨R⟩⟩ := hData
  rw [hEq]
  apply orderedWorldline_continuum_sandwich ν path s d collar K g hK hg
    (exterior w) FM F hInc reg regP regM
  intro q hq
  rcases hq with rfl|rfl|rfl
  · exact orderedWorldlineRawSignedRiemann_tiltLimit ν path s d collar K _ FM F R T
  · exact orderedWorldlineRawSignedRiemann_tiltLimit ν path s d collar K _ FM F Rplus T
  · exact orderedWorldlineRawSignedRiemann_tiltLimit ν path s d collar K _ FM F Rminus T

end TFIMCKG
