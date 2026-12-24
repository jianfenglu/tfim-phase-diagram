module
public import TFIMCKG.OrderedFKAmbientAxialStationaryEndpoint
public import TFIMCKG.FKCouplingMonotonicity

/-! Eventually positive finite native Born correlations from the two
remaining free equilibrium inputs. Decoded support is inherited from
the actual cylinder limit, not assumed separately. The finite radius
threshold may depend on the fixed axial separation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical Topology

theorem orderedFKAmbientFiniteAxialBorn_eventually_of_density_unique
    (K g a θ : ℝ) (hK : 0≤K) (hg : 0<g) (ha : 0<a) (hθ : θ<a^2)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (hDensity : a≤(μ:Measure OrderedFKAmbientDyadicCode).real
      (orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedContinuumFKSeam 0)))
    (hUnique : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),∀ p q,
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p →
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection q →
      C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q)
    (r : ℕ) (hr : 1≤r) :
    ∀ᶠ N : ℕ in atTop, θ≤orderedAxialFiniteBorn K g r N := by
  obtain ⟨ν,hν,hSupp⟩ := orderedFKAmbientFreeDyadic_simpleDecoded_exists K g hK hg
  have he : (ν:Measure OrderedFKAmbientDyadicCode)=(μ:Measure OrderedFKAmbientDyadicCode) :=
    orderedMultitimeCylinder_unique _ _ _ hν hμ
  have hS : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C := he ▸ hSupp
  have h := orderedFKAmbientAxialBornLower_from_density_unique K g a hK hg ha.le
    μ hμ hS hDensity hUnique
  obtain ⟨c,hc,hC⟩ := h r hr
  have hLim : Tendsto (orderedAxialFiniteBorn K g r) atTop (𝓝 c) := hC
  exact (hLim.eventually_const_lt (hθ.trans_le hc)).mono fun _ hn=>hn.le

theorem orderedAxialFiniteBorn_coupling_mono
    (v K g : ℝ) (hv : 0≤v) (hvK : v≤K) (hg : 0<g) (r N : ℕ) :
    orderedAxialFiniteBorn v g r N≤orderedAxialFiniteBorn K g r N := by
  let L := 2*(r+N)+1
  let x := criticalBoxCenter (r+N)
  let y := orderedCenteredAxialTarget (r+N) r (Nat.le_add_right r N)
  have h1 := fkTrotterSameTimeConnection_tendsto L .free v g hg x y
  have h2 := fkTrotterSameTimeConnection_tendsto L .free K g hg x y
  apply le_of_tendsto_of_tendsto' h1 h2
  intro M
  let s := @fkTrotterSrc L M .free
  let d := @fkTrotterDst L M .free
  have hJ (e : FKTrotterEdge L M .free) :
      fkTrotterCoupling v g e≤fkTrotterCoupling K g e := by
    rcases e with a|b
    · exact div_le_div_of_nonneg_right hvK (by positivity)
    · exact le_rfl
  apply fkFreeAverage_coupling_mono s d _ _ (fkTrotterCoupling_nonneg hv hg) hJ
  · intro ω
    split <;> norm_num
  · intro ω η h
    by_cases hω : fkIntrinsicConnected s d ω (x,0) (y,0)
    · have hη := fkIntrinsicConnected_mono h hω
      change (if fkIntrinsicConnected s d ω (x,0) (y,0) then (1:ℝ) else 0)≤
        (if fkIntrinsicConnected s d η (x,0) (y,0) then (1:ℝ) else 0)
      simp [hω,hη]
    · change (if fkIntrinsicConnected s d ω (x,0) (y,0) then (1:ℝ) else 0)≤
        (if fkIntrinsicConnected s d η (x,0) (y,0) then (1:ℝ) else 0)
      rw [if_neg hω]
      split <;> norm_num

/-- The ordered equilibrium input can be taken at a single favorable
smaller coupling v. No geometric assertion at the target K is needed. -/
theorem orderedFKAmbientFiniteAxialBorn_eventually_of_intermediate_density_unique
    (v K g a θ : ℝ) (hv : 0≤v) (hvK : v≤K) (hg : 0<g) (ha : 0<a) (hθ : θ<a^2)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R v hv g hg) μ)
    (hDensity : a≤(μ:Measure OrderedFKAmbientDyadicCode).real
      (orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedContinuumFKSeam 0)))
    (hUnique : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),∀ p q,
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p →
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection q →
      C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q)
    (r : ℕ) (hr : 1≤r) :
    ∀ᶠ N : ℕ in atTop, θ≤orderedAxialFiniteBorn K g r N :=
  (orderedFKAmbientFiniteAxialBorn_eventually_of_density_unique v g a θ hv hg ha hθ μ hμ
    hDensity hUnique r hr).mono fun N h=>h.trans (orderedAxialFiniteBorn_coupling_mono v K g hv hvK hg r N)

end TFIMCKG
