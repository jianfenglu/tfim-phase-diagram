module
public import TFIMCKG.ExteriorRegionalUniformTiltedReturn
public import TFIMCKG.RegionalReturnClock
public import TFIMCKG.RegionalStateDistance

/-! Appendix A Lemma 5.8: the early-channel return estimate at the
literal physical clock, for every joint exterior tilt on the late half-ball. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexOrder MatrixOrder
universe uAnc

/-- Amplified finite-time difference on any input, with an arbitrary
exterior perturbation, at the exact nested physical clocks. -/
theorem exterior_regional_uniform_nested_far_difference (M clock : ℝ) (hM : 0≤M) :
    ∃ c C : ℝ,∃ N : ℕ,0<c ∧ 0≤C ∧ 2≤N ∧ ∀(K g : ℝ),max |K| |g|≤M → ∀r₀ : ℕ,N≤r₀ → ∀ j k : ℕ,k<j →
    let R := regionalExpansionScale r₀
    ∀(L : ℕ) (b : Boundary) (x : Site L) {m : Type uAnc} [Fintype m] [DecidableEq m] [Nonempty m]
      (E : SpinCutMatrix (Site L) →⋆ₐ[ℂ] Matrix m m ℂ),Function.Injective E →
    ∀(V : Matrix m m ℂ) (hV : V.IsHermitian),
      (∀A∈spinCutAlgebra (spinLightConeBall b x (R j/2) : Set (Site L)),Commute V (E A)) →
    let B := spinLightConeBall b x (R k)
    let H := physicalEmbedding_hermitian E (hamiltonian_isHermitian L b K g)
    let p (i : B×Fin 3) := E (pauliProposals L (i.1.1,i.2))
    let t := Real.exp (clock*(1+(R k:ℝ))^4)
    ∀X,matrixTraceNorm (gaussianStateEvolution (H.add hV) p t X-gaussianStateEvolution H p t X)
      ≤(C*Real.exp (-c*(R j:ℝ)))*matrixTraceNorm X := by
  obtain ⟨θ,C,hθ,_,hC,hreturn⟩ := exterior_regional_uniform_tilted_state_return.{uAnc} M hM
  obtain ⟨N,hN,hclock⟩ := regional_nested_return_clock θ clock hθ
  refine ⟨θ/8,C*(9*Real.exp (2*θ)),N,by positivity,by positivity,hN,?_⟩
  intro K g hKg r₀ hr j k hj R L b x m _ _ _ E he V hV hv B H p t X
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
  have h := (hreturn K g hKg L b B (R j/4) hd E he V hV (fun y hy A hA=>hv A (hc y hy hA))
    (Real.exp (clock*(1+(R k:ℝ))^4)) (Real.exp_pos _).le).1 X
  have hcard : (B.card:ℝ)≤(2*(R k:ℝ)+1)^2 := by exact_mod_cast card_spinLightConeBall_le_square b x (R k)
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
      _ ≤ Real.exp (clock*(1+(R k:ℝ))^4)*(2*(R k:ℝ)+1)^2*C*Real.exp (-θ*((R j/4:ℕ)-1:ℝ)) := by gcongr
      _ = C*(Real.exp (clock*(1+(R k:ℝ))^4)*(2*(R k:ℝ)+1)^2*Real.exp (-θ*((R j/4:ℕ)-1:ℝ))) := by ring
      _ ≤ C*((9*Real.exp (2*θ))*Real.exp (-(θ/8)*(R j:ℝ))) := mul_le_mul_of_nonneg_left hw hC
      _ = _ := by ring
/-- Stability also holds with a previously imposed exterior modification
W (e.g. omitted cut bonds), and an independent joint perturbation F.
No bound on either W or F is required. -/
theorem exterior_regional_uniform_nested_cut_tilt_return (M clock : ℝ) (hM : 0≤M) :
    ∃ c C : ℝ,∃ N : ℕ,0<c ∧ 0≤C ∧ 2≤N ∧ ∀(K g : ℝ),max |K| |g|≤M → ∀r₀ : ℕ,N≤r₀ → ∀ j k : ℕ,k<j →
    let R := regionalExpansionScale r₀
    ∀(L : ℕ) (b : Boundary) (x : Site L) {m : Type uAnc} [Fintype m] [DecidableEq m] [Nonempty m]
      (E : SpinCutMatrix (Site L) →⋆ₐ[ℂ] Matrix m m ℂ),Function.Injective E →
    let Ext := fun V : Matrix m m ℂ=>∀A∈spinCutAlgebra (spinLightConeBall b x (R j/2) : Set (Site L)),Commute V (E A)
    ∀(W F : Matrix m m ℂ) (hW : W.IsHermitian) (hF : F.IsHermitian),Ext W → Ext F →
    let B := spinLightConeBall b x (R k)
    let H := physicalEmbedding_hermitian E (hamiltonian_isHermitian L b K g)
    let p (i : B×Fin 3) := E (pauliProposals L (i.1.1,i.2))
    let γ := gibbsState ((E (hamiltonian L b K g)+W)+F) ((H.add hW).add hF)
    let t := Real.exp (clock*(1+(R k:ℝ))^4)
    matrixTraceNorm (gaussianStateEvolution (H.add hW) p t γ-γ)≤C*Real.exp (-c*(R j:ℝ)) := by
  obtain ⟨c,C,N,hc,hC,hN,hh⟩ := exterior_regional_uniform_nested_far_difference.{uAnc} M clock hM
  refine ⟨c,C+C,N,hc,add_nonneg hC hC,hN,?_⟩
  intro K g hKg r₀ hr j k hj R L b x m _ _ _ E he Ext W F hW hF hw hf B H p γ t
  let γ' := gibbsState (E (hamiltonian L b K g)+(W+F)) (H.add (hW.add hF))
  have hcast {A B : Matrix m m ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) (e : A=B) : gibbsState A ha=gibbsState B hb := by cases e;rfl
  have e : γ=γ' := hcast _ _ (add_assoc ..)
  have hg := matrixTraceNorm_posSemidef_one (gibbsState_posDef _ (H.add (hW.add hF))).posSemidef
    (gibbsState_trace _ (H.add (hW.add hF)))
  change matrixTraceNorm γ'=1 at hg
  have h1 := hh K g hKg r₀ hr j k hj L b x E he W hW hw γ'
  have h2 := hh K g hKg r₀ hr j k hj L b x E he (W+F) (hW.add hF) (fun A hA=>(hw A hA).add_left (hf A hA)) γ'
  let U := gaussianStateEvolution H p t
  let V := gaussianStateEvolution (H.add hW) p t
  change matrixTraceNorm (V γ'-U γ')≤_*matrixTraceNorm γ' at h1
  change matrixTraceNorm (gaussianStateEvolution (H.add (hW.add hF)) p t γ'-U γ')≤_*matrixTraceNorm γ' at h2
  have hp (i : B×Fin 3) : (p i).IsHermitian := physicalEmbedding_hermitian E (pauliProposals_isHermitian L _)
  have hfix : gaussianStateEvolution (H.add (hW.add hF)) p t γ'=γ' :=
    gaussianStateEvolution_gibbs (H.add (hW.add hF)) p hp t
  rw [hg,mul_one] at h1 h2
  rw [hfix,matrixTraceNorm_sub_comm] at h2
  rw [e]
  exact (matrixTraceNorm_triangle (V γ') (U γ') γ').trans ((add_le_add h1 h2).trans_eq (by ring))

end TFIMCKG
