module

public import TFIMCKG.Unconditional.Correspondence.Trace
public import TFIMCKG.Unconditional.Mixing.Time
public import TFIMCKG.FieldCutThermodynamicLimit

/-!
# Literal forms of the two quantities in the mixing theorem

The trace norm may be evaluated by the positive square root, and the
threshold by nested limits of free, finite-volume expectations. The
statements use the original definitions on the left throughout.
-/
public section
namespace TFIMCKG.Mixing
open Filter
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology

/-- Ordinary (unnormalized) trace of the absolute difference divided by two.
The supremum includes every density matrix, regardless of its rank. -/
theorem mixingTime_eq_schatten (L : ℕ) (b : Boundary) (K g ε : ℝ) :
    mixingTime L b K g ε =
      sInf {t : ℝ | 0 ≤ t ∧ sSup {d : ℝ |
        ∃ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
          ρ.PosSemidef ∧ ρ.trace = 1 ∧
            let X := gaussianStateEvolution (hamiltonian_isHermitian L b K g)
              (pauliProposals L) t ρ - gibbsState _ (hamiltonian_isHermitian L b K g)
            (CFC.sqrt (Xᴴ * X)).trace.re / 2 = d} ≤ ε} := by
  rw [mixingTime_eq_inf_sup]
  simp only [distances, matrixTraceNorm_eq_trace_sqrt]

/-- The inner volume limit exists for every positive longitudinal field.
Its one-sided field limit is unique. -/
theorem thermal_limit {K g m : ℝ} (hm : HasThermalMagnetization K g m) :
    Tendsto (fun v => limUnder atTop (fun R : ℕ => thermalCenteredMean R K g v))
      (𝓝[>] (0:ℝ)) (𝓝 m) := by
  obtain ⟨M,hM,h⟩ := hm
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (hM v hv).limUnder_eq.symm

/-- Definition of the critical coupling in the article, with the traces
in the displayed order, volume first and positive field second. -/
theorem criticalCoupling_eq_limits (g : ℝ) (hg : 0 ≤ g) :
    tfimThermalCriticalCoupling g =
      sInf {K : ℝ | 0 ≤ K ∧ 0 < limUnder (𝓝[>] (0:ℝ)) (fun v =>
        limUnder atTop (fun R : ℕ =>
          let Q := hamiltonian (2*R+1) .free K g -
            (v:ℂ) • ∑ x : Site (2*R+1), pauliZ x
          (pauliZ (criticalBoxCenter R) * NormedSpace.exp (-Q)).trace.re /
            (NormedSpace.exp (-Q)).trace.re))} := by
  have ht (K v : ℝ) (R : ℕ) :
      let Q := hamiltonian (2*R+1) .free K g -
        (v:ℂ) • ∑ x : Site (2*R+1), pauliZ x
      (pauliZ (criticalBoxCenter R) * NormedSpace.exp (-Q)).trace.re /
        (NormedSpace.exp (-Q)).trace.re = thermalCenteredMean R K g v := by
    intro Q
    rw [Matrix.trace_mul_comm]
    rfl
  simp_rw [ht]
  unfold tfimThermalCriticalCoupling
  congr 1
  ext K
  refine and_congr_right fun hK => ?_
  constructor
  · rintro ⟨m,hm,h⟩
    exact hm.trans_eq (thermal_limit h).limUnder_eq.symm
  · intro h
    have hm := tfimThermalMagnetization_limit hK hg
    exact ⟨_,h.trans_eq (thermal_limit hm).limUnder_eq,hm⟩

end TFIMCKG.Mixing
