module
public import TFIMCKG.ExteriorMixtureEntropy
public import TFIMCKG.RegionalEntropyWindow
public import TFIMCKG.RegionalCutFixed
import all TFIMCKG.TraceMixing
import all TFIMCKG.EntropyFinite

/-! A fixed idle marginal removes the ambient reference dimension from
the real entropy loss. The cut Hamiltonian remains the original one. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker Topology
variable {i o j : Type*} [Fintype i] [DecidableEq i] [Nonempty i]
  [Fintype o] [DecidableEq o] [Nonempty o] [Fintype j]

theorem exterior_regional_fixed_marginal_entropy_drop
    (ρ τ : FaithfulDensityMatrix (i×o))
    (hM : exteriorPartialTrace τ.matrix=exteriorPartialTrace ρ.matrix)
    {Q : Matrix (i×o) (i×o) ℂ} (hQ : Q.IsHermitian) :
    umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ)≤
      2*Real.log (Fintype.card i:ℝ)+2*‖Q‖ := by
  let d := (Fintype.card i:ℝ)
  let S := exteriorReference ρ
  have hd : 0<d := by unfold d; positivity
  have hl0 := congrArg Complex.re (exteriorReference_log_pair ρ ρ rfl)
  have hl1 := congrArg Complex.re (exteriorReference_log_pair ρ τ hM)
  have hl : (ρ.matrix*matrixLog S.matrix S.posDef).trace.re=
      (τ.matrix*matrixLog S.matrix S.posDef).trace.re := hl0.trans hl1.symm
  have hId : umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ)=
      umegakiEntropy ρ S-umegakiEntropy τ S+(ρ.matrix*Q).trace.re-(τ.matrix*Q).trace.re := by
    rw [umegakiEntropy_gibbsDensity,umegakiEntropy_gibbsDensity]
    unfold umegakiEntropy
    simp only [mul_sub,Matrix.trace_sub,Complex.sub_re]
    linarith only [hl]
  have hDom : ρ.matrix≤d^2 • S.matrix := by
    have h := exterior_partial_trace_domination ρ.posDef.posSemidef
    change ρ.matrix≤d^2 • (d⁻¹ • ((1:Matrix i i ℂ)⊗ₖexteriorPartialTrace ρ.matrix))
    rw [smul_smul,pow_two,mul_assoc,mul_inv_cancel₀ hd.ne',mul_one]
    exact h
  have hρ := umegakiEntropy_le_log_of_domination ρ S (by positivity : 0<d^2) hDom
  rw [Real.log_pow] at hρ
  have ht := umegakiEntropy_nonneg τ S
  have hq (α : FaithfulDensityMatrix (i×o)) : |(α.matrix*Q).trace.re|≤‖Q‖ := by
    rw [Matrix.trace_mul_comm]
    exact (Complex.abs_re_le_norm _).trans
      ((norm_trace_mul_le_opNorm_mul_traceNorm Q α.matrix).trans_eq (by
        rw [matrixTraceNorm_posSemidef_one α.posDef.posSemidef α.trace_one,mul_one]))
  rw [hId]
  change _≤2*Real.log d+2*‖Q‖
  norm_num at hρ
  linarith only [hρ,ht,(abs_le.mp (hq ρ)).2,(abs_le.mp (hq τ)).1]

theorem exterior_regional_fixed_marginal_low_energy
    {Q : Matrix (i×o) (i×o) ℂ} (hQ : Q.IsHermitian) (p : j→Matrix (i×o) (i×o) ℂ)
    (hp : ∀i,(p i).IsHermitian) (ρ : FaithfulDensityMatrix (i×o))
    (E : FaithfulDensityMatrix (i×o)→ℝ) (hE : ∀η,E η≤gaussianEntropyProduction hQ p η)
    {a b : ℝ} (ha : 0≤a) (hab : a<b) :
    let S := gaussianFaithfulEvolution hQ p hp ρ
    exteriorPartialTrace (S b).matrix=exteriorPartialTrace (S a).matrix →
    ∃s∈Ioo a b, (b-a)*E (S s)≤2*Real.log (Fintype.card i:ℝ)+2*‖Q‖ := by
  intro S hM
  let D := fun u=>umegakiEntropy (S u) (gibbsDensity Q hQ)
  let I := fun u=>gaussianEntropyProduction hQ p (S u)
  have h (x : ℝ) (hx : 0≤x) : HasDerivWithinAt D (-I x) (Ici 0) x :=
    gaussianFaithfulEvolution_entropy_hasDerivWithinAt hQ p hp ρ hx
  obtain ⟨s,hs,hm⟩ := exists_hasDerivAt_eq_slope D (fun x=>-I x) hab
    (fun x hx=>(h x (ha.trans hx.1)).continuousWithinAt.mono (fun z hz=>ha.trans hz.1))
    (fun x hx=>(h x (ha.trans hx.1.le)).hasDerivAt (Ici_mem_nhds (ha.trans_lt hx.1)))
  have he := (eq_div_iff (sub_pos.mpr hab).ne').mp hm
  have hs' := mul_le_mul_of_nonneg_left (hE (S s)) (sub_pos.mpr hab).le
  change (b-a)*E (S s)≤(b-a)*I s at hs'
  have hb := exterior_regional_fixed_marginal_entropy_drop (S a) (S b) hM hQ
  change D a-D b≤_ at hb
  exact ⟨s,hs,by linarith only [he,hs',hb]⟩

theorem exterior_regional_genuine_idle_marginal {Q : Matrix i i ℂ}
    (hQ : Q.IsHermitian) (p : j→Matrix i i ℂ) (hp : ∀j,(p j).IsHermitian)
    (ρ : FaithfulDensityMatrix (i×o)) (t : ℝ) :
    let J := physicalIdleEmbedding (n:=i) (m:=o)
    let hQ' := physicalEmbedding_hermitian J hQ
    let p' := fun j=>J (p j)
    let hp' := fun j=>physicalEmbedding_hermitian J (hp j)
    exteriorPartialTrace (gaussianFaithfulEvolution hQ' p' hp' ρ t).matrix=
      exteriorPartialTrace ρ.matrix := by
  intro J hQ' p' hp'
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro A
  let X := (1:Matrix i i ℂ)⊗ₖA
  have hc (B : Matrix i i ℂ) : Commute X (J B) := by
    change ((1:Matrix i i ℂ)⊗ₖA)*(B⊗ₖ(1:Matrix o o ℂ))=
      (B⊗ₖ(1:Matrix o o ℂ))*((1:Matrix i i ℂ)⊗ₖA)
    rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,one_mul,mul_one,mul_one,one_mul]
  have hz := gaussianHeisenberg_zero_of_commute hQ' p' hp' (hc Q) (fun j=>hc (p j))
  let u := max 0 t
  let G := (gaussianHeisenbergLinearMap hQ' p').toContinuousLinearMap
  have hg : (u • G) X=(0:ℂ) • X := by
    change u • gaussianHeisenbergLinearMap hQ' p' X=_
    rw [gaussianHeisenbergLinearMap_apply hQ' p' hp',hz,smul_zero,zero_smul]
  have hG : NormedSpace.exp (u • G) X=X := by
    have h := endExp_apply_of_eigenvector (u • G) X 0 hg
    simpa only [Complex.exp_zero,one_smul] using h
  rw [←exteriorPartialTrace_trace_pair,←exteriorPartialTrace_trace_pair]
  have h := gaussianStateEvolution_trace_dual hQ' p' hp' u X ρ.matrix
  change (X*gaussianStateEvolution hQ' p' u ρ.matrix).trace=(NormedSpace.exp (u • G) X*ρ.matrix).trace at h
  rw [hG] at h
  change (gaussianStateEvolution hQ' p' u ρ.matrix*X).trace=(ρ.matrix*X).trace
  exact (Matrix.trace_mul_comm _ X).trans (h.trans (Matrix.trace_mul_comm X _))

end TFIMCKG
