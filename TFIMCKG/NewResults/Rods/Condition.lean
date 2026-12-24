module

public import TFIMCKG.NewResults.Rods.PairLimit

/-! Conditioning in the two-slice Poincaré inequality, p. 161, L5877–5879. -/

public section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

/-- The rate here is still that of full-rod refreshment. The right side
uses only the two endpoint configurations off each site. -/
theorem tfim_pair_condition (L : ℕ) (b : Boundary) (K : ℝ) {g : ℝ}
    (hL : 0 < L) (hg : 0 < g) (Y : SpinCutMatrix (Site L))
    (hn : ‖gaussianVectorizeEquiv _ Y‖ = 1) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let w := fun y x => ‖S y x‖ ^ 2
    let f := fun y x => Y y x / S y x
    rodHeatBathGap L b K g hL hg *
      (1 - ‖inner ℂ (tfimGaussianGibbsVector L b K g) (gaussianVectorizeEquiv _ Y)‖ ^ 2) ≤
      ∑ i, ∑ y, ∑ x, w y x * ‖f y x - pairFiberMean i w f y x‖ ^ 2 := by
  intro S w f
  let t : OrderedUnitWorldlineTime := ⟨1/2, by norm_num⟩
  let F := fun ω => f (rodSnapshot t ω) (rodSnapshot 0 ω)
  let u := fun i ω => pairFiberMean i w f (rodSnapshot t ω) (rodSnapshot 0 ω)
  have h := tfim_rodPairLaw L b K hL hg
  have ht := rodHeatBathGap_complex_le_sum_sq L b K g hL hg F
    (measurable_pair_test (measurable_rodSnapshot t) (measurable_rodSnapshot 0) f)
    (bounded_snapshot_test t 0 f) u (fun i => measurable_pairFiberMean i t 0 w f)
    (fun i => bounded_snapshot_test t 0 (pairFiberMean i w f))
  dsimp only [F] at ht
  rw [h.integral_real (fun y x => ‖f y x‖ ^ 2), h f, tfim_pair_second_moment L b K hg Y hn,
    tfim_pair_mean L b K hg Y] at ht
  exact ht.trans_eq (Finset.sum_congr rfl fun i _ =>
    h.integral_real (fun y x => ‖f y x - pairFiberMean i w f y x‖ ^ 2))

end TFIMCKG
