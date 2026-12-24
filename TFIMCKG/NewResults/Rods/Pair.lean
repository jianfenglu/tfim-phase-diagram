module

public import TFIMCKG.NewResults.Rods.Fiber
public import TFIMCKG.NewResults.Rods.Projection
public import TFIMCKG.NewResults.Rods.PairVariance
public import TFIMCKG.NewResults.Rods.PairRatio

/-! Two-slice reduction of L.2.7 (L5877–5880). The physical two-time
distribution is a separate obligation. -/

@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

variable {L : ℕ}

/-- Finite observables determine the entire two-slice law. The first
spin configuration is read at 1/2, the second at 0. -/
def TFIMRodPairLaw (L : ℕ) (b : Boundary) (K g : ℝ) (hg : 0 < g) : Prop :=
  let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
  let μ := rodMeasure L b K ⟨g,hg.le⟩
  ∀ f : SpinConfig (Site L) → SpinConfig (Site L) → ℂ,
    (∫ ω, f (rodSnapshot ⟨1/2, by norm_num⟩ ω) (rodSnapshot 0 ω) ∂μ) =
      ∑ y, ∑ x, ((‖S y x‖ ^ 2 : ℝ) : ℂ) * f y x

variable {b : Boundary} {K g : ℝ} {hg : 0 < g}

theorem TFIMRodPairLaw.integral_real (hlaw : TFIMRodPairLaw L b K g hg)
    (f : SpinConfig (Site L) → SpinConfig (Site L) → ℝ) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let μ := rodMeasure L b K ⟨g,hg.le⟩
    (∫ ω, f (rodSnapshot ⟨1/2, by norm_num⟩ ω) (rodSnapshot 0 ω) ∂μ) =
      ∑ y, ∑ x, ‖S y x‖ ^ 2 * f y x := by
  intro S μ
  apply Complex.ofReal_injective
  simpa only [integral_complex_ofReal, Complex.ofReal_sum, Complex.ofReal_mul] using
    hlaw (fun y x => (f y x : ℂ))

theorem tfim_pair_fiber_flip (L : ℕ) (b : Boundary) (K : ℝ) (hg : 0 < g)
    (f : SpinConfig (Site L) → SpinConfig (Site L) → ℂ) (i : Site L) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let w := fun y x => ‖S y x‖ ^ 2
    ∑ y, ∑ x, w y x * ‖f y x - pairFiberMean i w f y x‖ ^ 2 ≤
      tfimPairRatioBound K g ^ 2 / 4 * ∑ y, ∑ x, w y x *
        (‖f y x - f (flip i y) x‖^2 + ‖f y x - f y (flip i x)‖^2) := by
  intro S w
  refine pairFiberMean_flip_bound i w ?_
    (fun _ _ _ _ => tfim_pair_weights_ratio L b K hg i) f
  intro y x
  apply pow_pos
  apply norm_pos_iff.mpr
  intro h
  have hp := (tfim_sqrt_gibbsDensity_apply_pos L b K hg y x).2
  change 0 < (S y x).re at hp
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-- Reduction to the directed flip energies. The only distributional
input is the joint law at the two named times. The comparison uses a
bounded predictor measurable with respect to the entire exterior. -/
theorem tfim_rod_flip_variance_of_inputs (hL : 0 < L)
    (hlaw : TFIMRodPairLaw L b K g hg) (Y : SpinCutMatrix (Site L))
    (hY : ‖gaussianVectorizeEquiv _ Y‖ = 1) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let f := fun y x => Y y x / S y x
    rodHeatBathGap L b K g hL hg *
      (1 - ‖inner ℂ (tfimGaussianGibbsVector L b K g) (gaussianVectorizeEquiv _ Y)‖ ^ 2) ≤
        tfimPairRatioBound K g ^ 2 / 4 * ∑ i, ∑ y, ∑ x, ‖S y x‖ ^ 2 *
          (‖f y x - f (flip i y) x‖ ^ 2 + ‖f y x - f y (flip i x)‖ ^ 2) := by
  intro S f
  let t : OrderedUnitWorldlineTime := ⟨1/2, by norm_num⟩
  let w := fun y x => ‖S y x‖ ^ 2
  let F := fun ω => f (rodSnapshot t ω) (rodSnapshot 0 ω)
  let U := fun i ω => pairFiberMean i w f (rodSnapshot t ω) (rodSnapshot 0 ω)
  let μ := rodMeasure L b K ⟨g,hg.le⟩
  have hm : (∫ ω, F ω ∂μ) =
      inner ℂ (tfimGaussianGibbsVector L b K g) (gaussianVectorizeEquiv _ Y) :=
    (hlaw f).trans (tfim_pair_mean L b K hg Y)
  have hs : (∫ ω, ‖F ω‖ ^ 2 ∂μ) = 1 :=
    (hlaw.integral_real fun y x => ‖f y x‖ ^ 2).trans (tfim_pair_second_moment L b K hg Y hY)
  have hf := measurable_pair_test (measurable_rodSnapshot t) (measurable_rodSnapshot 0) f
  have h := rodHeatBathGap_complex_le_sum_sq L b K g hL hg F hf
    (bounded_snapshot_test t 0 f) U (fun i => measurable_pairFiberMean i t 0 w f)
    (fun i => bounded_snapshot_test t 0 (pairFiberMean i w f))
  dsimp only at h
  rw [hs, hm] at h
  refine h.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (hlaw.integral_real fun y x => ‖f y x - pairFiberMean i w f y x‖^2).trans_le
    (tfim_pair_fiber_flip L b K hg f i)

end TFIMCKG
