module
public import TFIMCKG.EntropyFlowRotationPhysicalCut
public import TFIMCKG.ExteriorPathFilterContinuity

/-! A jointly continuous exact commutator in the physical entropy generator.
No eigenvector basis is selected along the Gibbs path. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem entropyFlowRotation_diff_data {Q R : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (hR : R.IsHermitian) (A B : Matrix n n ℂ) :
    ‖entropyFlowRotation hQ A-entropyFlowRotation hR B‖ ≤
      (‖A-B‖+2*‖A‖*‖Q-R‖)*entropyFlowRotationMoment 1 := by
  apply entropyFlowRotation_cut_of_history hQ hR A B
    (by positivity) (by norm_num) (by linarith only [Real.pi_gt_three])
  intro u
  have hB : ‖heisenbergTime R A u-heisenbergTime R B u‖=‖A-B‖ := by
    have he : heisenbergTime R A u-heisenbergTime R B u=heisenbergTime R (A-B) u := by
      simp only [heisenbergTime,Matrix.mul_sub,Matrix.sub_mul]
    rw [he,norm_heisenbergTime_spectral _ _ hR]
  have hx : |u| ≤ Real.exp |u| := by linarith only [Real.add_one_le_exp |u|]
  have hy : 1 ≤ Real.exp |u| := Real.one_le_exp_iff.mpr (abs_nonneg _)
  rw [one_mul,add_mul]
  calc
    _ ≤ ‖heisenbergTime Q A u-heisenbergTime R A u‖+
        ‖heisenbergTime R A u-heisenbergTime R B u‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2*‖A‖*‖Q-R‖*Real.exp |u|+‖A-B‖*Real.exp |u| := by
      rw [hB]
      apply add_le_add
      · exact (exterior_orbit_perturbation_linear hQ hR A u).trans
          (mul_le_mul_of_nonneg_left hx (by positivity))
      · exact (mul_one ‖A-B‖).symm.le.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    _ = _ := add_comm .. 

theorem entropyFlowRotation_continuous_on {I : Type*} [PseudoMetricSpace I] {s : Set I}
    (Q A : I→Matrix n n ℂ) (hQ : ∀ t,(Q t).IsHermitian)
    (hQcon : ContinuousOn Q s) (hAcon : ContinuousOn A s) :
    ContinuousOn (fun t=>entropyFlowRotation (hQ t) (A t)) s := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let C := (1+2*‖A t‖)*(1+entropyFlowRotationMoment 1)
  have hC : 0<C := mul_pos (by positivity) (by linarith [entropyFlowRotationMoment_nonneg 1])
  have hδ : 0<ε/C := div_pos hε hC
  obtain ⟨δ,hδ',hNearQ⟩ := Metric.continuousWithinAt_iff.mp (hQcon t ht) _ hδ
  obtain ⟨γ,hγ',hNearA⟩ := Metric.continuousWithinAt_iff.mp (hAcon t ht) _ hδ
  refine ⟨min δ γ,lt_min hδ' hγ',fun u hu hdist=>?_⟩
  have hq := hNearQ hu (hdist.trans_le (min_le_left ..))
  have ha := hNearA hu (hdist.trans_le (min_le_right ..))
  rw [dist_eq_norm,norm_sub_rev] at hq ha ⊢
  apply (entropyFlowRotation_diff_data (hQ t) (hQ u) (A t) (A u)).trans_lt
  have hM := entropyFlowRotationMoment_nonneg 1
  calc
    _ ≤ (ε/C+2*‖A t‖*(ε/C))*entropyFlowRotationMoment 1 :=
      mul_le_mul_of_nonneg_right
        (add_le_add ha.le (mul_le_mul_of_nonneg_left hq.le (by positivity))) hM
    _ < ε/C+2*‖A t‖*(ε/C) + (ε/C+2*‖A t‖*(ε/C))*entropyFlowRotationMoment 1 := by
      have h := add_pos_of_pos_of_nonneg hδ (by positivity : 0≤2*‖A t‖*(ε/C))
      linarith only [h]
    _ = ε := by
      have he : ε/C*C=ε := div_mul_cancel₀ _ hC.ne'
      convert he using 1
      dsimp only [C]
      ring

variable [Nonempty n]

theorem entropyFlowEuclideanRotation_continuous :
    Continuous (entropyFlowEuclideanRotation (n:=n)) :=
  (exterior_multiplier_continuous true).sub (exterior_multiplier_continuous false)

theorem entropyFlowEuclideanRotation_path_continuous_on {I : Type*} [PseudoMetricSpace I] {s : Set I}
    (Q A : I→Matrix n n ℂ) (hQ : ∀ t,(Q t).IsHermitian)
    (hQcon : ContinuousOn Q s) (hAcon : ContinuousOn A s) :
    ContinuousOn (fun t=>entropyFlowEuclideanRotation (entropyFlowRotation (hQ t) (A t))) s :=
  entropyFlowEuclideanRotation_continuous.comp_continuousOn
    (entropyFlowRotation_continuous_on Q A hQ hQcon hAcon)

end TFIMCKG
