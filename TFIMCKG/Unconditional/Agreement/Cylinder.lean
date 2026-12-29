module
public import TFIMCKG.Unconditional.Agreement.TestBound
public import TFIMCKG.Unconditional.Limit.Wired
public import TFIMCKG.OrderedFKAmbientFiniteTestMonotone

/-! Transfer of the mesh estimate to physical finite-volume tests.
A shell with index `m` lives on the same graph as a free box of
radius `m+1`. First let the mesh refine at each fixed radius. -/
@[expose] public noncomputable section
namespace TFIMCKG.Agreement
open Filter MeasureTheory
open scoped Classical Topology BigOperators

attribute [local instance] orderedFKCenteredTag_measurableSpace
local instance (R : ℕ) : MeasurableSingletonClass (OrderedCenteredHaloInterior R ⊕ Site (2*R+1)) :=
  orderedFKCenteredTag_measurableSingleton R

variable {I : Type} [Fintype I]

/-- Both tests use the same genuine physical graph of radius `m+1`. -/
def testGap (K : ℝ) (hK : 0 ≤ K) (g : ℝ) (hg : 0 < g)
    (q : I → OrderedFKDyadicIndex OrderedFKAmbientTag) (F : (I → Bool) → ℝ) (m : ℕ) : ℝ :=
  |(∫ C, F (fun i => C (q i)) ∂orderedFKAmbientWiredShellDyadicLaw m K hK g hg) -
    ∫ C, F (fun i => C (q i)) ∂orderedFKAmbientFreeDyadicLaw (m+1) K hK g hg|

private theorem wired_read (m : ℕ) (K : ℝ) (hK : 0 ≤ K) (g : ℝ) (hg : 0 < g)
    (q : I → OrderedFKDyadicIndex OrderedFKAmbientTag) (F : (I → Bool) → ℝ)
    (z : I → OrderedCenteredHaloInterior (m+1) ⊕ Site (2*(m+1)+1))
    (hz : ∀ i, orderedFKCenteredTag (m+1) (z i) = (q i).1) :
    (∫ C, F (fun i => C (q i)) ∂orderedFKAmbientWiredShellDyadicLaw m K hK g hg) =
      ∫ w, orderedFKDyadicTestCircle (fun i => (z i,(q i).2)) F w
        ∂orderedPhysicalFKWiredMarkLaw (@orderedRectBondSrc (2*(m+1)) (2*(m+1))) orderedRectBondDst
          {v | criticalBoxBoundary (m+1) v} (fun _ => K) (fun _ => hK) g hg := by
  rw [orderedFKAmbientWiredShellDyadicLaw, orderedFKAmbientWiredShell_pins]
  have hF : Measurable (fun C : OrderedFKAmbientDyadicCode => F (fun i => C (q i))) :=
    (measurable_of_finite F).comp (Measurable.of_eval (fun i => measurable_pi_apply (q i)))
  rw [integral_map (orderedFKAmbientDyadicReadout_measurable (m+1)).aemeasurable
    hF.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  apply congrArg F
  exact funext fun i => orderedFKAmbientDyadicReadout_registered (m+1) w (q i) (z i) (hz i)

private theorem bound_of_lower (m : ℕ) (K : ℝ) (hK : 0 ≤ K) (g : ℝ) (hg : 0 < g)
    (q : I → OrderedFKDyadicIndex OrderedFKAmbientTag) (F : (I → Bool) → ℝ)
    (hF : ∀ a, F a ∈ Set.Icc (0:ℝ) 1)
    (z : I → OrderedCenteredHaloInterior (m+1) ⊕ Site (2*(m+1)+1))
    (hz : ∀ i, orderedFKCenteredTag (m+1) (z i) = (q i).1)
    {b : ℝ} (hb : b < testGap K hK g hg q F m) :
    ∀ᶠ M in atTop, b < ∑ i, tagGap (m+1) M K g (z i) := by
  have h₀ (a) : |F a| ≤ 1 := (abs_of_nonneg (hF a).1).trans_le (hF a).2
  let s := @orderedRectBondSrc (2*(m+1)) (2*(m+1))
  let d := @orderedRectBondDst (2*(m+1)) (2*(m+1))
  let p : I → OrderedFKDyadicIndex (OrderedCenteredHaloInterior (m+1) ⊕ Site (2*(m+1)+1)) :=
    fun i => (z i,(q i).2)
  have hw := orderedFKWiredDyadicPhysical_indexed_tendsto s d {x | criticalBoxBoundary (m+1) x}
    (fun _ => K) (fun _ => hK) g hg p F h₀
  have hf := orderedFKDyadicTestPhysical_tendsto s d (fun _ => K) (fun _ => hK) g hg p F h₀
  rw [testGap, wired_read m K hK g hg q F z hz,
    orderedFKAmbientDyadicFiniteTest_integral_read (m+1) K hK g hg q F z hz] at hb
  filter_upwards [(hw.sub hf).abs.eventually_const_lt hb] with M hM
  exact hM.trans_le (mesh_test_bound (m+1) M hK hg p F hF)

/-- Any eventual lower bound on a physical test discrepancy gives an eventual
lower bound on the smaller square's excess spatial density. -/
theorem testGap_lower {K g : ℝ} (hK : 0 < K) (hg : 0 < g)
    (q : I → OrderedFKDyadicIndex OrderedFKAmbientTag) (F : (I → Bool) → ℝ)
    (hF : ∀ a, F a ∈ Set.Icc (0:ℝ) 1) {b : ℝ}
    (hb : ∀ᶠ m in atTop, b < testGap K hK.le g hg q F m) :
    ∀ᶠ x in (sample : Filter (ℕ × ℕ)),
      b < (Fintype.card I * (1 + 8*g*Real.exp (8*K))) * densityGap K g x := by
  have hfit : ∀ᶠ r in atTop, ∀ i : I, ∃ z, orderedFKCenteredTag r z = (q i).1 :=
    eventually_all.mpr fun i => orderedFKAmbientTag_eventually_fits (q i).1
  have hfar : Tendsto (fun r : ℕ => 4*r) atTop atTop :=
    tendsto_atTop_mono (fun r => by change r ≤ 4*r; omega) tendsto_id
  apply eventually_sample
  filter_upwards [eventually_gt_atTop 0, hfit, hfar.eventually hb] with r hr h₁ h₂
  choose w hw using h₁
  let z := fun i => Sum.map (orderedFKCenteredBondEmbedding (centerFit r))
    (orderedFKCenteredSiteEmbedding (centerFit r)) (w i)
  have hz (i : I) : orderedFKCenteredTag (4*r+1) (z i) = (q i).1 :=
    (orderedFKCenteredEmbedding_tag (centerFit r) (centerFit_center r) (w i)).trans (hw i)
  filter_upwards [bound_of_lower (4*r) K hK.le g hg q F hF z hz h₂] with M hM
  refine hM.trans_le ?_
  calc
    _ ≤ ∑ _ : I, (1 + 8*g*Real.exp (8*K)) * densityGap K g (r,M) :=
      Finset.sum_le_sum fun i _ => tagGap_center_le hr M hK hg (w i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]

/-- Equality of every [0,1]-valued finite observation at a coupling with
vanishing excess density. No exchange of a mesh and a volume limit is used. -/
theorem integral_eq {K g : ℝ} (hK : 0 < K) (hg : 0 < g)
    (hd : Tendsto (densityGap K g) (sample : Filter (ℕ × ℕ)) (𝓝 0))
    (free wired : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hf : OrderedMultitimeCylinderConvergence
      (fun R => orderedFKAmbientFreeDyadicLaw R K hK.le g hg) free)
    (hw : OrderedBGWiredDyadicPhysicalInput K hK.le g hg wired)
    (q : I → OrderedFKDyadicIndex OrderedFKAmbientTag) (F : (I → Bool) → ℝ)
    (hF : ∀ a, F a ∈ Set.Icc (0:ℝ) 1) :
    (∫ C, F (fun i => C (q i)) ∂(free : Measure OrderedFKAmbientDyadicCode)) =
      ∫ C, F (fun i => C (q i)) ∂(wired : Measure OrderedFKAmbientDyadicCode) := by
  have hw' := orderedFKAmbientDyadicFiniteTest_integral_limit _ _ hw.physicalCylinderLimit q F
  have hf' := (orderedFKAmbientDyadicFiniteTest_integral_limit _ _ hf q F).comp
    (tendsto_add_atTop_nat 1)
  by_contra h
  obtain ⟨b, hb, hlt⟩ := exists_between (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h)))
  have hlo := testGap_lower hK hg q F hF ((hw'.sub hf').abs.eventually_const_lt hlt)
  have hhi := hd.const_mul ((Fintype.card I:ℝ) * (1 + 8*g*Real.exp (8*K)))
  rw [mul_zero] at hhi
  obtain ⟨x, hl, hu⟩ := (hlo.and (hhi.eventually_lt_const hb)).exists
  exact (not_lt_of_ge hu.le) hl

end TFIMCKG.Agreement
