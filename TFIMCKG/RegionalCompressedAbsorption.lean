module
public import TFIMCKG.RegionalCompressedNestedReturn
public import TFIMCKG.RegionalConditionalAbsorption
/-! Compressed form of Appendix A Lemma 5.8. The entropy and smoothing
costs count sites of D, not sites of Λ, on the physical joint register
H_D ⊗ H_D. The two hypotheses are the named static exterior-tilt
conclusion and the entropy-production domination of the half-ball
square-root Dirichlet energy. No semigroup comparison is assumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators

def regionalJointHamiltonian {L : ℕ} (b : Boundary) (K g : ℝ) (D : Finset (Site L)) :=
  physicalIdleEmbedding (m:=SpinConfig D) (regionalCompressedHamiltonian b K g D)

theorem regionalJointHamiltonian_hermitian {L : ℕ} (b : Boundary) (K g : ℝ) (D : Finset (Site L)) :
    (regionalJointHamiltonian b K g D).IsHermitian :=
  physicalEmbedding_hermitian _ (regionalCompressedHamiltonian_hermitian b K g D)

def regionalJointProposals {L : ℕ} (D B : Finset (Site L)) (hs : B⊆D) (i : B×Fin 3) :=
  physicalIdleEmbedding (m:=SpinConfig D) (regionalCompressedPauli D i.1.1 (hs i.1.2) i.2)

theorem regionalJointProposals_hermitian {L : ℕ} (D B : Finset (Site L)) (hs : B⊆D) (i : B×Fin 3) :
    (regionalJointProposals D B hs i).IsHermitian :=
  physicalEmbedding_hermitian _ (regionalCompressedPauli_hermitian D _ _ _)

theorem tfimRegional_compressed_absorption (K g clock : ℝ) :
    ∃ c C : ℝ,∃ N : ℕ,0<c ∧ 0≤C ∧ 2≤N ∧ ∀r₀ : ℕ,N≤r₀ → ∀ j k : ℕ,k<j →
    let R := regionalExpansionScale r₀
    ∀(L : ℕ) (b : Boundary) (x : Site L) (D : Finset (Site L)),
    let B := spinLightConeBall b x (R k)
    let U := spinLightConeBall b x (R j)
    let W := spinLightConeBall b x (R j/2)
    ∀(hB : B⊆D) (hU : U⊆D) (hW : W⊆D),spinLightConeBall b x (R j/2+1)⊆D →
    let Q := regionalJointHamiltonian b K g D
    let hQ := regionalJointHamiltonian_hermitian b K g D
    let p := regionalJointProposals D B hB
    let q := regionalJointProposals D U hU
    let w := regionalJointProposals D W hW
    let E := fun η : FaithfulDensityMatrix (SpinConfig D×SpinConfig D)=>gaussianParentForm Q w (CFC.sqrt η.matrix)
    let u := Real.exp (clock*(1+(R k:ℝ))^4)
    let T := Real.exp (clock*(1+(R j:ℝ))^4)
    let M := max |K| |g|
    ∀a,0<a → a<T → ∀d : ℝ,
    (∀η,Real.pi*E η≤gaussianEntropyProduction hQ q η) →
    (∀η : FaithfulDensityMatrix (SpinConfig D×SpinConfig D),
      (T-a)*(Real.pi*E η)≤(D.card:ℝ)*(2*Real.log 2+10*M) →
      ∃V,∃hV : V.IsHermitian, compressedExterior D W V ∧
        let γ := gibbsDensity (Q+V) (hQ.add hV)
        let σ := gibbsDensity Q hQ
        umegakiEntropy η σ-umegakiEntropy γ σ≤d ∧ ((η.matrix-γ.matrix)*V).trace.re=0) →
    let Φ := gaussianRegionalSemigroupCP hQ p (regionalJointProposals_hermitian D B hB) u (Real.exp_pos _).le
    let Ψ := gaussianRegionalSemigroupCP hQ q (regionalJointProposals_hermitian D U hU) T (Real.exp_pos _).le
    let ε := 2*((Real.exp 1*(1+(D.card:ℝ)*(Real.log 2+5*M))/a)*(T-a)+Real.sqrt (2*d))+
      C*Real.exp (-c*(R j:ℝ))
    (∀X,X.IsHermitian → ‖Ψ (Φ X)-Ψ X‖≤ε*‖X‖) ∧
    ∀X,‖Ψ (Φ X)-Ψ X‖≤2*ε*‖X‖ := by
  obtain ⟨c,C,N,hc,hC,hN,hh⟩ := tfimRegional_compressed_nested_tilt_return K g clock
  refine ⟨c,C,N,hc,hC,hN,?_⟩
  intro r₀ hr j k hj R L b x D B U W hB hU hW hpad Q hQ p q w E u T M a ha haT d hEP hs Φ Ψ ε
  obtain ⟨hc0,he0⟩ := regionalCompressed_joint_costs b K g D
  have h := gaussian_nested_absorption_from_low_energy hQ p q (regionalJointProposals_hermitian D B hB)
    (regionalJointProposals_hermitian D U hU) (u:=u) (Real.exp_pos _).le ha haT E Real.pi hEP
    (compressedExterior D W) (d:=d) (δ:=0) (β:=C*Real.exp (-c*(R j:ℝ))) (by positivity)
    (fun η hη=>by
      obtain ⟨V,hV,hv,hd,he⟩ := hs η (hη.trans he0)
      exact ⟨V,hV,hv,hd,he.le⟩)
    (fun V hV hv=>hh r₀ hr j k hj L b x D hB hpad V hV hv)
  dsimp only at h
  rw [add_zero] at h
  let ε₀ := 2*((gaussianClockConstant Q/a)*(T-a)+Real.sqrt (2*d))+C*Real.exp (-c*(R j:ℝ))
  have he : ε₀≤ε := by
    dsimp only [ε₀,ε];gcongr;exact hc0
  exact ⟨fun X hX=>(h.1 X hX).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)),
    fun X=>(h.2 X).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (norm_nonneg _))⟩
end TFIMCKG
