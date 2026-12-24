module
public import TFIMCKG.OrderedPositiveRationalCylinders

/-! Exact shifted-box inclusion and the cofinal squeeze of marked
rational cylinder laws. Positivity tests, not time averages, are
compared by finite spatial domain monotonicity. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal ENNReal Topology Interval

def orderedLatticeCenteredBox (R : ℕ) : Set (ℤ×ℤ) :=
  {x | -(R:ℤ)≤x.1 ∧ x.1≤(R:ℤ) ∧ -(R:ℤ)≤x.2 ∧ x.2≤(R:ℤ)}

def orderedLatticeShiftedBox (c : ℤ×ℤ) (R : ℕ) : Set (ℤ×ℤ) :=
  {z | z-c∈orderedLatticeCenteredBox R}

theorem orderedCenteredPhysicalSite_range (R : ℕ) :
    Set.range (orderedCenteredPhysicalSite R)=orderedLatticeCenteredBox R := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    have hx := i.1.isLt
    have hy := i.2.isLt
    change -(R:ℤ)≤(i.1.val:ℤ)-R ∧ (i.1.val:ℤ)-R≤(R:ℤ) ∧
      -(R:ℤ)≤(i.2.val:ℤ)-R ∧ (i.2.val:ℤ)-R≤(R:ℤ)
    omega
  · intro hz
    change -(R:ℤ)≤z.1 ∧ z.1≤(R:ℤ) ∧ -(R:ℤ)≤z.2 ∧ z.2≤(R:ℤ) at hz
    let ix : Fin (2*R+1) := ⟨(z.1+R).toNat,by omega⟩
    let iy : Fin (2*R+1) := ⟨(z.2+R).toNat,by omega⟩
    refine ⟨(ix,iy),?_⟩
    apply Prod.ext <;> dsimp [orderedCenteredPhysicalSite,ix,iy] <;> omega

theorem orderedLatticeBox_shift_sandwich (c : ℤ×ℤ) (a R : ℕ)
    (h₁ : -(a:ℤ)≤c.1 ∧ c.1≤(a:ℤ)) (h₂ : -(a:ℤ)≤c.2 ∧ c.2≤(a:ℤ)) :
    orderedLatticeCenteredBox R ⊆ orderedLatticeShiftedBox c (R+a) ∧
      orderedLatticeShiftedBox c (R+a) ⊆ orderedLatticeCenteredBox (R+a+a) := by
  constructor <;> intro z hz
  · change -(R:ℤ)≤z.1 ∧ z.1≤(R:ℤ) ∧ -(R:ℤ)≤z.2 ∧ z.2≤(R:ℤ) at hz
    change -((R+a:ℕ):ℤ)≤z.1-c.1 ∧ z.1-c.1≤((R+a:ℕ):ℤ) ∧
      -((R+a:ℕ):ℤ)≤z.2-c.2 ∧ z.2-c.2≤((R+a:ℕ):ℤ)
    omega
  · change -((R+a:ℕ):ℤ)≤z.1-c.1 ∧ z.1-c.1≤((R+a:ℕ):ℤ) ∧
      -((R+a:ℕ):ℤ)≤z.2-c.2 ∧ z.2-c.2≤((R+a:ℕ):ℤ) at hz
    change -((R+a+a:ℕ):ℤ)≤z.1 ∧ z.1≤((R+a+a:ℕ):ℤ) ∧
      -((R+a+a:ℕ):ℤ)≤z.2 ∧ z.2≤((R+a+a:ℕ):ℤ)
    omega

def orderedRationalGlobalShift (c : ℤ×ℤ) (X : OrderedGlobalRationalPath) : OrderedGlobalRationalPath :=
  fun z=>X (z.1+c,z.2)

theorem orderedRationalGlobalShift_measurable (c : ℤ×ℤ) :
    Measurable (orderedRationalGlobalShift c) :=
  Measurable.of_eval (fun z=>measurable_pi_apply (z.1+c,z.2))

theorem orderedPositiveRationalCylinder_shift (c : ℤ×ℤ)
    (S : Finset ((ℤ×ℤ)×OrderedWorldlineRationalTime)) :
    orderedRationalGlobalShift c ⁻¹' orderedPositiveRationalCylinder S =
      orderedPositiveRationalCylinder (S.image (fun z=>(z.1+c,z.2))) := by
  ext X
  constructor
  · intro h k hk
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
    exact h z hz
  · intro h z hz
    exact h _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩)

theorem orderedPositiveRationalCylinder_tendsto {I : Type}
    (μs : ℕ→Measure (I→Bool)) (μ : Measure (I→Bool))
    (h : OrderedMultitimeCylinderConvergence μs μ) (S : Finset I) :
    Tendsto (fun n=>(μs n).real (orderedPositiveRationalCylinder S)) atTop
      (𝓝 (μ.real (orderedPositiveRationalCylinder S))) := by
  simpa only [integral_indicator_one (orderedPositiveRationalCylinder_measurable S)] using
    orderedMultitimeCylinder_finiteObservable_tendsto μs μ h _
      (orderedPositiveRationalCylinder_finite S)

/-- The only geometric probability input: for the *actual* plus law,
every fixed finite all-true test is squeezed between the centered
radius R and radius R+2a laws when the observed box is shifted.
The literal inclusions are strict by using one extra collar unit.
No infinite phase stationarity is used or stated here. -/
def OrderedPinnedFiniteShiftSqueeze (g : ℝ≥0) (K : ℝ) : Prop :=
  ∀ (c : ℤ×ℤ) (S : Finset ((ℤ×ℤ)×OrderedWorldlineRationalTime)),
    let a := max c.1.natAbs c.2.natAbs+1
    let D := orderedPositiveRationalCylinder S
    ∀ᶠ R in atTop,
      (orderedAmbientRationalGibbs (R+a+a) (.pin true) g K true).real D≤
      ((orderedAmbientRationalGibbs (R+a) (.pin true) g K true).map (orderedRationalGlobalShift c)).real D ∧
      ((orderedAmbientRationalGibbs (R+a) (.pin true) g K true).map (orderedRationalGlobalShift c)).real D≤
      (orderedAmbientRationalGibbs R (.pin true) g K true).real D

theorem orderedAmbientPlusLimit_shift (g : ℝ≥0) (K : ℝ)
    (μ : Measure OrderedGlobalRationalPath) [IsProbabilityMeasure μ]
    (h : OrderedMultitimeCylinderConvergence (fun n=>orderedAmbientRationalGibbs n (.pin true) g K true) μ)
    (hSqueeze : OrderedPinnedFiniteShiftSqueeze g K) (c : ℤ×ℤ) :
    μ.map (orderedRationalGlobalShift c)=μ := by
  let T := orderedRationalGlobalShift c
  let _ : IsProbabilityMeasure (μ.map T) :=
    inferInstance
  let a := max c.1.natAbs c.2.natAbs+1
  let μs := fun R=>orderedAmbientRationalGibbs R (.pin true) g K true
  apply orderedPositiveRationalCylinders_ext
  intro S
  let D := orderedPositiveRationalCylinder S
  have hM : Tendsto (fun R=>((μs (R+a)).map T).real D) atTop (𝓝 ((μ.map T).real D)) := by
    have hMe := orderedRationalGlobalShift_measurable c
    have hD := orderedPositiveRationalCylinder_measurable S
    have he (ρ : Measure OrderedGlobalRationalPath) : (ρ.map T).real D =
        ρ.real (orderedPositiveRationalCylinder (S.image (fun z => (z.1+c,z.2)))) := by
      rw [measureReal_def,Measure.map_apply (show Measurable T from hMe) hD]
      change (ρ (orderedRationalGlobalShift c ⁻¹' orderedPositiveRationalCylinder S)).toReal=_
      rw [orderedPositiveRationalCylinder_shift]
      rfl
    simp_rw [he]
    exact (orderedPositiveRationalCylinder_tendsto μs μ h _).comp (tendsto_add_atTop_nat a)
  have hMid := orderedPositiveRationalCylinder_tendsto μs μ h S
  have hFar := (hMid.comp (tendsto_add_atTop_nat a)).comp (tendsto_add_atTop_nat a)
  obtain hLo := hSqueeze c S
  exact le_antisymm (le_of_tendsto_of_tendsto hM hMid (hLo.mono (fun _ hh=>hh.2)))
    (le_of_tendsto_of_tendsto hFar hM (hLo.mono (fun _ hh=>hh.1)))

theorem orderedAmbientMinusLimit_shift_of_plus (μp μm : Measure OrderedGlobalRationalPath)
    (hFlip : μp.map orderedRationalGlobalSpinFlip=μm) (c : ℤ×ℤ)
    (hPlus : μp.map (orderedRationalGlobalShift c)=μp) :
    μm.map (orderedRationalGlobalShift c)=μm := by
  let T := orderedRationalGlobalShift c
  have hT := orderedRationalGlobalShift_measurable c
  rw [←hFlip,Measure.map_map hT orderedRationalGlobalSpinFlip_measurable]
  have he : T∘orderedRationalGlobalSpinFlip=orderedRationalGlobalSpinFlip∘T := rfl
  rw [he,←Measure.map_map orderedRationalGlobalSpinFlip_measurable hT,hPlus]

end TFIMCKG
