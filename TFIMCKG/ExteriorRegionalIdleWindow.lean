module
public import TFIMCKG.ExteriorRegionalIdleSmoothing
public import TFIMCKG.ExteriorRegionalIdleEntropyDrop
public import TFIMCKG.ExteriorRegionalGaussianProduction

/-! Existence of a genuine late low-energy time, with the cost in the
active cut alone, and a trace-distance comparison with the true final
state. No restriction on state, correlations, or reference dimension. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n a j : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype a] [DecidableEq a] [Nonempty a] [Fintype j]

theorem exterior_regional_idle_faithful_window {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian) (ρ : FaithfulDensityMatrix (n×a))
    (E : FaithfulDensityMatrix (n×a)→ℝ) {u v : ℝ} (hu : 0<u) (huv : u<v) :
    let J := physicalIdleEmbedding (n:=n) (m:=a)
    let hR := physicalEmbedding_hermitian J hQ
    let q := fun i=>J (p i)
    let hq := fun i=>physicalEmbedding_hermitian J (hp i)
    let S := gaussianFaithfulEvolution hR q hq ρ
    (∀η,E η≤gaussianEntropyProduction hR q η) →
    ∃s∈Ioo u v,
      (v-u)*E (S s)≤2*Real.log (Fintype.card n:ℝ)+2*‖Q‖ ∧
      matrixTraceNorm ((S v).matrix-(S s).matrix)≤(exteriorRegionalIdleClock Q/u)*(v-u) := by
  intro J hR q hq S hEn
  have hM (t : ℝ) : exteriorPartialTrace (S t).matrix=exteriorPartialTrace ρ.matrix :=
    exterior_regional_genuine_idle_marginal hQ p hp ρ t
  obtain ⟨s,hs,hE⟩ := exterior_regional_fixed_marginal_low_energy hR q hq ρ E hEn hu.le huv
    ((hM v).trans (hM u).symm)
  have hQn : ‖J Q‖=‖Q‖ := NonUnitalStarAlgHom.norm_map J physicalIdleEmbedding_injective Q
  refine ⟨s,hs,hE.trans_eq (by rw [hQn]),?_⟩
  have hsp := hu.trans hs.1
  have hvp := hu.trans huv
  have hh := exterior_regional_idle_state_window hQ p hp hsp hs.2.le ρ.matrix
  rw [matrixTraceNorm_posSemidef_one ρ.posDef.posSemidef ρ.trace_one,mul_one] at hh
  change matrixTraceNorm (gaussianStateEvolution hR q (max 0 v) ρ.matrix-
    gaussianStateEvolution hR q (max 0 s) ρ.matrix)≤_
  rw [max_eq_right hvp.le,max_eq_right hsp.le]
  refine hh.trans (mul_le_mul (div_le_div_of_nonneg_left ?_ hu hs.1.le)
    (sub_le_sub_left hs.1.le v) (sub_nonneg.mpr hs.2.le) ?_)
  · unfold exteriorRegionalIdleClock
    have hd : 1≤(Fintype.card n:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty n)
    have hl := Real.log_nonneg hd
    positivity
  · exact div_nonneg (by
      unfold exteriorRegionalIdleClock
      have hd : 1≤(Fintype.card n:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty n)
      have hl := Real.log_nonneg hd
      positivity) hu.le

end TFIMCKG
