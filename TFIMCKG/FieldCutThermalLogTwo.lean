module
public import TFIMCKG.CriticalLogTwoScalar
public import TFIMCKG.FieldCutThermalCriticalRates

/-! The sharper logarithm at the exact thermal threshold, explicitly
conditional on the volume-free square-root clustering estimate for
the original full CKG parent at that parameter. The verified static
shell supplies the actual separated pair on each open or periodic box. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix ComplexOrder

theorem tfim_critical_three_rates_logTwo_of_clustering {g : ℝ} (hg : 0≤g)
    (hCluster : TFIMSquareRootClustering (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ A : ℝ,0<A ∧ ∀ (L : ℕ) (b : Boundary),8≤L →
      let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
      let η := A*Real.log ((L:ℝ)+2)^2/(L:ℝ)^2
      tfimGaussianKMSGap L b K g≤η ∧
      (∀ α : ℝ,(∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        α*umegakiEntropy ρ σ≤gaussianEntropyProduction (hamiltonian_isHermitian L b K g)
          (pauliProposals L) ρ) → α≤2*η) ∧
      (∀ t : ℝ,0≤t → (∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
        ρ.PosSemidef → ρ.trace=1 → matrixTraceNorm
          (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ-σ.matrix)/2≤1/4) →
        Real.log 2 / η≤t) := by
  intro K
  have hK : 0<K := tfim_thermalCriticalCoupling_pos hg
  let c := 1/(8*K*Real.exp (2*g))
  have hc : 0<c := by dsimp [c]; positivity
  obtain ⟨A,hA,hbound⟩ := tfim_critical_gap_logTwo_of_clustering K g (1/8) c
    (by norm_num) hc hCluster
  refine ⟨A,hA,?_⟩
  intro L b hL σ η
  have hL' : 0<L := by omega
  obtain ⟨x,y,hd,hs⟩ := criticalWindow_spanning_of_shell K g c hK.le hg hc
    (critical_freeShell_at_thermalThreshold_simon hg (tfim_thermalOrderedSet_nonempty g hg)) L hL b
  have hgap := hbound L b x y hd hs
  refine ⟨hgap,fun α hα=>(tfimGaussian_MLSI_rate_le_two_mul_KMSGap L b K g α hL' hα).trans
    (mul_le_mul_of_nonneg_left hgap (by norm_num)),?_⟩
  intro t ht hmix
  have hp := (tfimGaussianKMSGap_characterization L b K g hL').1
  exact (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) hp hgap).trans
    (tfimGaussianStateEvolution_log_two_div_gap_le_of_half_trace_le_quarter L b K g t hL' ht hmix)

end TFIMCKG
