module

public import TFIMCKG.Unconditional.Unique.Compare
public import TFIMCKG.OrderedNativeFromBGMovingWired

/-!
# Upper pairs under a common dyadic limit

No assertion of uniqueness of the infinite cluster is used. At any fixed
dyadic resolution the estimator reads a finite list of the same ambient
coordinates under either boundary condition. The common cylinder limit
forces their atom probabilities together. Refining the resolution removes
the uniform error, identifying the wired pair with intrinsic reachability.
-/

public section
namespace TFIMCKG.Unique
open Filter MeasureTheory
open scoped Classical Topology

private theorem error_tendsto (N : ℕ) (g : ℝ) :
    Tendsto (fun n : ℕ => 2 * error N n g) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (12*g + (4*g)^2) / (2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  simpa only [error, mul_zero] using (((h.const_mul (N:ℝ)).const_mul 2).const_mul 2)

private theorem approximation (N : ℕ) (g : ℝ) (X Y : ℕ → ℝ) {y : ℝ}
    (hy : Tendsto Y atTop (𝓝 y))
    (h : ∀ n, ∃ D : ℕ → ℝ, Tendsto D atTop (𝓝 0) ∧
      ∀ m, |X m - Y m| ≤ 2 * error N n g + D m) :
    Tendsto X atTop (𝓝 y) := by
  have hdiff : Tendsto (fun m => X m - Y m) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := ((error_tendsto N g).eventually_lt_const hε).exists
    obtain ⟨D,hD,H⟩ := h n
    filter_upwards [hD.eventually_lt_const (sub_pos.mpr hn)] with m hm
    rw [Real.dist_eq, sub_zero]
    exact (H m).trans_lt (by linarith only [hm])
  simpa only [sub_add_cancel, zero_add] using hdiff.add hy

private theorem free_inside (K g : ℝ) (hK : 0 < K) (hg : 0 < g)
    (ν : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hFree : OrderedMultitimeCylinderConvergence
      (fun R => orderedFKAmbientFreeDyadicLaw R K hK.le g hg) ν)
    (p q : OrderedContinuumFKPoint) :
    Tendsto (fun R => (orderedFKAmbientFreeDyadicLaw R K hK.le g hg).real
      (orderedFKAmbientInsideConnection R p q)) atTop
      (𝓝 ((ν : Measure OrderedFKAmbientDyadicCode).real
        (orderedContinuumFKReached orderedFKAmbientInsideConnection p q))) := by
  have hs := orderedFKAmbientNativeDecoded_of_limit K g hK.le hg ν hFree
  have h := orderedFKAmbientInsideJoint_fullBox_tendsto K g hK.le hg ν hFree hs
    (Finset.univ : Finset Unit) (fun _ => p) (fun _ => q)
  simpa [orderedFKAmbientInsideJoint, orderedFKAmbientReachedJoint] using h

/-- Wired connectivity in the moving box has the free intrinsic limit at
every positive coupling where the two native laws have a common limit. -/
theorem upperPair_tendsto (K g : ℝ) (hK : 0 < K) (hg : 0 < g)
    (ν : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hFree : OrderedMultitimeCylinderConvergence
      (fun R => orderedFKAmbientFreeDyadicLaw R K hK.le g hg) ν)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK.le g hg ν)
    (b : ℕ) (p q : OrderedContinuumFKPoint)
    (x y : ∀ n : ℕ, Site (2*(b+n)+1))
    (hx : ∀ n, orderedCenteredPhysicalSite (b+n) (x n) = p.1)
    (hy : ∀ n, orderedCenteredPhysicalSite (b+n) (y n) = q.1) :
    Tendsto (fun n => (orderedFKAmbientWiredShellDyadicLaw (b+n) K hK.le g hg).real
      (orderedFKAmbientHaloUpperPair (b+n) p q (x n) (y n))) atTop
      (𝓝 ((ν : Measure OrderedFKAmbientDyadicCode).real
        (orderedContinuumFKReached orderedFKAmbientInsideConnection p q))) := by
  have hb : Tendsto (fun m : ℕ => b+m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_left m b) tendsto_id
  have hb' : Tendsto (fun m : ℕ => b+m+1) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_succ (b+m)) hb
  refine approximation (Fintype.card (Site (2*b+1))) g _ _
    ((free_inside K g hK hg ν hFree p q).comp hb') ?_
  intro n
  obtain ⟨S,hS,hpair⟩ := rectangle_pair n (x 0) (y 0) (index_lt n p.2.val) (index_lt n q.2.val)
  let μ m := orderedFKAmbientWiredShellDyadicLaw (b+m) K hK.le g hg
  let ρ m := orderedFKAmbientFreeDyadicLaw (b+m+1) K hK.le g hg
  let A := atomEvent (ambient b n S)
  let D (m : ℕ) := cap n K g ^ S.card * ∑ a, |(μ m).real (A a) - (ρ m).real (A a)|
  refine ⟨D, ?_, fun m => comparison_boxes (Nat.le_add_right b m) hK hg p q
    (x 0) (y 0) (hx 0) (hy 0) (x m) (y m) (hx m) (hy m) S hS hpair⟩
  have he (a : S → Bool) : Tendsto (fun m => |(μ m).real (A a) - (ρ m).real (A a)|)
      atTop (𝓝 0) := by
    have h₁ := (atomEvent_tendsto (ambient b n S) a hBG.physicalCylinderLimit).comp hb
    have h₂ := (atomEvent_tendsto (ambient b n S) a hFree).comp hb'
    simpa only [μ, ρ, A, Function.comp_apply, sub_self, abs_zero] using (h₁.sub h₂).abs
  have hl := (tendsto_finsetSum Finset.univ fun a _ => he a).const_mul (cap n K g ^ S.card)
  simp only [Finset.sum_const_zero, mul_zero] at hl
  exact hl

end TFIMCKG.Unique
