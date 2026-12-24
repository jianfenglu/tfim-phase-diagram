module
public import TFIMCKG.RegionalPairIntegral
public import TFIMCKG.RegionalEntropyPairScales

/-! Appendix A Proposition 7.5: bound on the sum of the single-pair
derivative contributions over every source site, Kraus index and scale.
The remaining assumptions are recorded in the theorem, rather than
assumed complete or multiscale norm estimates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators

abbrev regionalPairIndex (L : ℕ) := (SpinConfig (Site L)×SpinConfig (Site L))×Bool

def regionalEntropyScaleH {L : ℕ} (b : Boundary) (K g clock : ℝ) (r₀ j : ℕ) (x : Site L) :
    regionalPairIndex L→SpinCutMatrix (Site L) :=
  let r := regionalExpansionScale r₀ j
  tfimRegionalH L b K g (spinLightConeBall b x r) (Real.exp (clock*(1+(r:ℝ))^4)) (Real.exp_pos _).le

def regionalEntropyScaleC {L : ℕ} (b : Boundary) (K g clock : ℝ) (r₀ j : ℕ)
    (o : Site L→SpinCutMatrix (Site L)) (x : Site L) : regionalPairIndex L→SpinCutMatrix (Site L) :=
  let r := regionalExpansionScale r₀ j
  let Φ k := (regionalResidualChannel b K g clock x r₀ k : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
  tfimRegionalC L b K g (spinLightConeBall b x r) (Real.exp (clock*(1+(r:ℝ))^4)) (Real.exp_pos _).le
    (regionalResidualIterate Φ (o x) j)

/-- The named single-region decay and nested absorption inputs, together
with the bare local, uniformly bounded, Hermitian sources. -/
def RegionalSourceDecay {L : ℕ} (b : Boundary) (K g clock β M E Q : ℝ) (r₀ : ℕ)
    (o : Site L→SpinCutMatrix (Site L)) : Prop :=
  ∀ x, (o x).IsHermitian ∧ ‖o x‖≤Q ∧ o x∈spinCutAlgebra (spinLightConeBall b x r₀ : Set (Site L)) ∧
    let r := regionalExpansionScale r₀
    let Φ j := (regionalResidualChannel b K g clock x r₀ j : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
    (∀j,‖Φ j (o x)‖≤M*Real.exp (-β*(r j:ℝ))) ∧
    (∀ j k,k<j → ∀X,‖Φ j (Φ k X)-Φ j X‖≤(E*Real.exp (-β*(r j:ℝ)))*‖X‖)

set_option maxHeartbeats 1000000 in
/-- The absolute pair contributions, including the complete finite set
of physical sources and Kraus indices, are summable in the expansion
scale; their total is bounded by the conjugated number form. The
constant precedes lattice size, boundary, transport and entropy input.
The input on δ is *only* the single-pair formula, not a summed estimate. -/
theorem tfimRegional_absolute_entropy_derivative (K g clock β M E Q : ℝ) (hβ : 0<β)
    (hM : 0≤M) (hE : 0≤E) (hQ : 0≤Q) (r₀ : ℕ) (hr : 2≤r₀) :
    ∃ D : ℝ,0≤D ∧ ∀(L : ℕ) (b : Boundary) (U : ℝ) (W : TFIMExcitationFrame L),0≤U →
      RegionalTransportFrame b K g W U →
    ∀(o : Site L→SpinCutMatrix (Site L)),RegionalSourceDecay b K g clock β M E Q r₀ o →
    ∀(Y : SpinCutMatrix (Site L)) (δ : ℕ→Site L×regionalPairIndex L→ℝ) (c : ℝ),0≤c →
    let H := hamiltonian_isHermitian L b K g
    (∀j p, |δ j p| ≤ c*entropyEndpointIntegral H (regionalEntropyScaleH b K g clock r₀ j p.1 p.2) Y*
        entropyEndpointIntegral H (regionalEntropyScaleC b K g clock r₀ j o p.1 p.2) Y) →
    Summable (fun j=>∑p,|δ j p|) ∧
      (∑'j,∑p,|δ j p|) ≤ c*D*(1+U)^2*excitationTransportedNumber W Y := by
  classical
  obtain ⟨D,hD,hp⟩ := tfim_physical_pair_integral.{0}
  obtain ⟨θ,η,a,V₁,V₂,_,_,ha,hV₁,hV₂,hm⟩ :=
    tfimRegional_all_entropy_pair_scales K g clock β M E Q hβ hM hE hQ 4
  let r := regionalExpansionScale r₀
  let s := regionalCombinedCore θ η clock r₀
  let Z₁ (j : ℕ) := V₁*(1+(s j:ℝ))^(4+6 : ℕ)
  let Z₂ (j : ℕ) := V₂*(1+(s j:ℝ))^(4+8 : ℕ)*(1+(j:ℝ))*Real.exp (-a*(regionalPreviousScale r₀ j:ℝ))
  have hp₁ (j) : 0≤Z₁ j := by dsimp only [Z₁];positivity
  have hp₂ (j) : 0≤Z₂ j := by dsimp only [Z₂];positivity
  obtain ⟨hs,hm'⟩ := hm r₀ hr
  change Summable (fun j=>Z₁ j*Z₂ j) at hs
  refine ⟨D*(∑'j,Z₁ j*Z₂ j),mul_nonneg hD (tsum_nonneg fun j=>mul_nonneg (hp₁ j) (hp₂ j)),?_⟩
  intro L b U W hU hW o ho Y δ c hc H hδ
  let N := excitationTransportedNumber W Y
  let F := c*D*(1+U)^2*N
  have hn : 0≤N := Finset.sum_nonneg (fun _ _=>by positivity)
  have hh (j : ℕ) : ∑p,|δ j p| ≤ F*(Z₁ j*Z₂ j) := by
    have hEndpoint (x : Site L) (u v : ℝ) :=
      let h := ho x
      hm' L b x (o x) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 j u v
    have hy := hp L b K g U W hU hW (regionalEntropyScaleH b K g clock r₀ j)
      (regionalEntropyScaleC b K g clock r₀ j o) (Z₁ j) (Z₂ j) (hp₁ j) (hp₂ j)
      (fun x t=>(hEndpoint x t t).1) (fun x t=>(hEndpoint x t t).2)
      Y (fun p=>|δ j p|) c hc (fun p=>by simpa only [abs_abs] using hδ j p)
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _=>abs_nonneg _)] at hy
    exact hy.trans_eq (by dsimp only [F,N];ring)
  have hsum := (hs.mul_left F).of_nonneg_of_le (fun _=>Finset.sum_nonneg fun _ _=>abs_nonneg _) hh
  refine ⟨hsum,((hsum.tsum_le_tsum hh (hs.mul_left F)).trans_eq ?_)⟩
  rw [tsum_mul_left]
  dsimp only [F,N];ring

end TFIMCKG
