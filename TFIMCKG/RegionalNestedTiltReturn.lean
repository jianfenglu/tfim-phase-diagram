module
public import TFIMCKG.RegionalTiltedStateReturn
public import TFIMCKG.RegionalReturnClock
public import TFIMCKG.RegionalStateDistance

/-! Appendix A Lemma 5.8: the early-channel return estimate at the
literal physical clock, for every joint exterior tilt on the late half-ball. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators
universe uAnc

/-- The early update at time exp(clock (1+R_k)^4) almost fixes the
Gibbs state of any tilt exterior to B_{R_j/2}. The right side decays
in R_j rather than R_k, even when j=k+1. Any intermediate state pays
twice its actual trace distance to this tilted Gibbs state. -/
theorem tfimRegional_nested_tilt_return (K g clock : ℝ) :
    ∃ c C : ℝ,∃ N : ℕ,0<c ∧ 0≤C ∧ 2≤N ∧ ∀r₀ : ℕ,N≤r₀ → ∀ j k : ℕ,k<j →
    let R := regionalExpansionScale r₀
    ∀(L : ℕ) (b : Boundary) (x : Site L) {m : Type uAnc} [Fintype m] [DecidableEq m] [Nonempty m]
      (E : SpinCutMatrix (Site L) →⋆ₐ[ℂ] Matrix m m ℂ),Function.Injective E →
    ∀(V : Matrix m m ℂ) (hV : V.IsHermitian),
      (∀A∈spinCutAlgebra (spinLightConeBall b x (R j/2) : Set (Site L)),Commute V (E A)) →
    let B := spinLightConeBall b x (R k)
    let H := physicalEmbedding_hermitian E (hamiltonian_isHermitian L b K g)
    let p (i : B×Fin 3) := E (pauliProposals L (i.1.1,i.2))
    let γ := gibbsState (E (hamiltonian L b K g)+V) (H.add hV)
    let T := gaussianStateEvolution H p (Real.exp (clock*(1+(R k:ℝ))^4))
    matrixTraceNorm (T γ-γ)≤C*Real.exp (-c*(R j:ℝ)) ∧
    ∀ρ,matrixTraceNorm (T ρ-ρ)≤2*matrixTraceNorm (ρ-γ)+C*Real.exp (-c*(R j:ℝ)) := by
  obtain ⟨θ,C,hθ,_,hC,hreturn⟩ := tfimRegional_tilted_state_return.{uAnc} K g
  obtain ⟨N,hN,hclock⟩ := regional_nested_return_clock θ clock hθ
  refine ⟨θ/8,C*(9*Real.exp (2*θ)),N,by positivity,by positivity,hN,?_⟩
  intro r₀ hr j k hj R L b x m _ _ _ E he V hV hv B H p γ T
  have hmono := (regionalExpansionScale_strictMono r₀ (hN.trans hr)).monotone
  have hR : (R k)^5≤R j := hmono (Nat.succ_le_of_lt hj)
  have hRk : N≤R k := hr.trans (hmono (Nat.zero_le k))
  obtain ⟨hd,hlen,hw⟩ := hclock hRk hR
  have hc (y : Site L) (hy : y∈B) : spinCutAlgebra (spinLightConeBall b y (R j/4) : Set (Site L))≤
      spinCutAlgebra (spinLightConeBall b x (R j/2) : Set (Site L)) := by
    apply Algebra.adjoin_mono; rintro P ⟨z,hz,hP⟩
    have hx := (mem_spinLightConeBall_iff_dist b x y (R k)).mp hy
    have hz' := (mem_spinLightConeBall_iff_dist b y z (R j/4)).mp hz
    have hl := (tfimCutGraph_reachable b x y).dist_triangle_left z
    exact ⟨z,(mem_spinLightConeBall_iff_dist b x z (R j/2)).mpr (by omega),hP⟩
  have h := (hreturn L b B (R j/4) hd E he V hV (fun y hy A hA=>hv A (hc y hy hA))
    (Real.exp (clock*(1+(R k:ℝ))^4)) (Real.exp_pos _).le).2
  have hcard : (B.card:ℝ)≤(2*(R k:ℝ)+1)^2 := by exact_mod_cast card_spinLightConeBall_le_square b x (R k)
  have hbound : matrixTraceNorm (T γ-γ) ≤ C*(9*Real.exp (2*θ))*Real.exp (-(θ/8)*(R j:ℝ)) := by
    apply h.trans
    calc
      _ ≤ Real.exp (clock*(1+(R k:ℝ))^4)*(2*(R k:ℝ)+1)^2*C*Real.exp (-θ*((R j/4:ℕ)-1:ℝ)) := by gcongr
      _ = C*(Real.exp (clock*(1+(R k:ℝ))^4)*(2*(R k:ℝ)+1)^2*Real.exp (-θ*((R j/4:ℕ)-1:ℝ))) := by ring
      _ ≤ C*((9*Real.exp (2*θ))*Real.exp (-(θ/8)*(R j:ℝ))) := mul_le_mul_of_nonneg_left hw hC
      _ = _ := by ring
  refine ⟨hbound,fun ρ=>?_⟩
  have hp (a : B×Fin 3) : (p a).IsHermitian := physicalEmbedding_hermitian E (pauliProposals_isHermitian L _)
  exact (gaussianStateEvolution_return_nearby H p hp _ (Real.exp_pos _).le ρ γ).trans
    (add_le_add (le_refl _) hbound)

end TFIMCKG
