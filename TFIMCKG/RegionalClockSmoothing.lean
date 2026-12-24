module
public import TFIMCKG.GaussianHalfPlaneContraction
public import TFIMCKG.BanachLogTimeSmoothing
public import TFIMCKG.RegionalEntropyWindow

/-! Proposition 5.7 and Lemma 5.8: actual finite-dimensional Gaussian
CKG smoothing and transfer from the selected low-energy time to the
physical endpoint for arbitrary joint inputs. There is no gap, mixing,
primitivity, analytic interpolation, or differentiability hypothesis. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

def gaussianClockConstant (Q : Matrix n n ℂ) : ℝ :=
  Real.exp 1 * (1+ (Real.log (Fintype.card n:ℝ)/2 + ‖Q‖))

theorem gaussianHeisenberg_smoothing {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) {s : ℝ} (hs : 0<s) :
    let H := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
    s*‖NormedSpace.exp (s • H)*H‖≤gaussianClockConstant Q := by
  intro H
  have hc : 1≤(Fintype.card n:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty n)
  have hl := Real.log_nonneg hc
  let B := Real.log (Fintype.card n:ℝ)/2+‖Q‖
  apply exp_generator_smoothing H (B:=B) (by dsimp [B];positivity) (fun u hu=>gaussianRegionalSemigroup_norm_le hQ p hp u hu.le) _ hs
  intro z hz
  apply (gaussianHeisenberg_halfplane hQ p hp z hz).trans_eq
  change Real.sqrt (Fintype.card n:ℝ)*Real.exp ‖Q‖=Real.exp (Real.log (Fintype.card n:ℝ)/2+‖Q‖)
  rw [Real.exp_add,←Real.log_sqrt (by positivity),Real.exp_log (by positivity)]

/-- Sharp transfer needed here is a constant proportional to log dim
and the Hamiltonian norm, times the relative time-window length. -/
theorem gaussianStateEvolution_clock_smoothing {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) {s t : ℝ} (hs : 0<s) (hst : s≤t) (ρ : Matrix n n ℂ) :
    matrixTraceNorm (gaussianStateEvolution hQ p t ρ-gaussianStateEvolution hQ p s ρ) ≤
      ((gaussianClockConstant Q/s)*(t-s))*matrixTraceNorm ρ := by
  let H := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
  let A := fun u : ℝ=>NormedSpace.exp (u • H)
  have hh := exp_generator_time_window H hs hst (fun _ hu=>gaussianHeisenberg_smoothing hQ p hp hu)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ((norm_nonneg _).trans hh) (norm_nonneg _))
  intro X
  change ‖(X*(gaussianStateEvolution hQ p t ρ-gaussianStateEvolution hQ p s ρ)).trace‖≤_
  rw [mul_sub,Matrix.trace_sub,gaussianStateEvolution_trace_dual hQ p hp,gaussianStateEvolution_trace_dual hQ p hp]
  change ‖(A t X*ρ).trace-(A s X*ρ).trace‖≤_
  rw [←Matrix.trace_sub,←sub_mul]
  have ht' := (norm_trace_mul_le_opNorm_mul_traceNorm ((A t-A s) X) ρ).trans
    (mul_le_mul_of_nonneg_right (((A t-A s).le_opNorm X).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg X))) (norm_nonneg _))
  exact ht'.trans_eq (by dsimp only [matrixTraceNorm];ring)

/-- A single *actual* selected time has low entropy-production energy
and is known to be trace-close to the later fixed-time output. -/
theorem gaussianFaithfulEvolution_window_bridge {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (ρ : FaithfulDensityMatrix n)
    (E : FaithfulDensityMatrix n→ℝ) (c : ℝ)
    (hE : ∀η,c*E η≤gaussianEntropyProduction hQ p η) {a b : ℝ} (ha : 0<a) (hab : a<b) :
    let S := gaussianFaithfulEvolution hQ p hp ρ
    ∃s∈Ioo a b, (b-a)*(c*E (S s))≤Real.log (Fintype.card n:ℝ)+2*‖Q‖ ∧
      matrixTraceNorm ((S b).matrix-(S s).matrix)≤(gaussianClockConstant Q/a)*(b-a) := by
  intro S
  obtain ⟨s,hs,_,hen⟩ := gaussianFaithfulEvolution_exists_low_energy hQ p hp ρ E c hE ha.le hab
  refine ⟨s,hs,hen,?_⟩
  have hs' := ha.trans hs.1
  have hb := gaussianStateEvolution_clock_smoothing hQ p hp hs' hs.2.le ρ.matrix
  rw [matrixTraceNorm_posSemidef_one ρ.posDef.posSemidef ρ.trace_one,mul_one] at hb
  change matrixTraceNorm (gaussianStateEvolution hQ p (max 0 b) ρ.matrix-gaussianStateEvolution hQ p (max 0 s) ρ.matrix)≤_
  rw [max_eq_right (ha.trans hab).le,max_eq_right hs'.le]
  apply hb.trans
  have hc := (mul_nonneg hs'.le (norm_nonneg _)).trans (gaussianHeisenberg_smoothing hQ p hp hs')
  exact mul_le_mul (div_le_div_of_nonneg_left hc ha hs.1.le) (sub_le_sub_left hs.1.le b)
    (sub_nonneg.mpr hs.2.le) (div_nonneg hc ha.le)

end TFIMCKG
