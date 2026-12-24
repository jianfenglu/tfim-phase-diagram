module
public import TFIMCKG.ExteriorRegionalLiftEnergy
public import TFIMCKG.ExteriorUniformCollarClock
public import TFIMCKG.ExteriorTiltedRegisterGapBridge

/-! The absolute normalized parent-energy difference in an arbitrary
joint cut register. All boundedness is physical, not on the ancillary
dimension or the spectrum of the input state. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
universe uIdle

theorem exterior_regional_uniform_augmented_cut_energy (M : ℝ) (hM : 0≤M) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧
      ∀(K g : ℝ),max |K| |g|≤M →
      ∀(L : ℕ) (b : Boundary) (W D : Finset (Site L)) (r : ℕ),0<r →
      (∀x∈W,spinLightConeBall b x (r+1)⊆D) →
      ∀{a : Type uIdle} [Fintype a] [DecidableEq a] [Nonempty a]
        (J : SpinCutMatrix (Site L)→⋆ₐ[ℂ]Matrix a a ℂ),Function.Injective J →
      ∀ρ : FaithfulDensityMatrix a,
      let Q := J (hamiltonian L b K g)
      let R := J (spinInteriorHamiltonian (bonds L b) D K g)
      let p := fun i : W×Fin 3=>J (exteriorTFIMRegionalProposal L W i)
      gaussianParentForm Q p (CFC.sqrt ρ.matrix)≤
        gaussianParentForm R p (CFC.sqrt ρ.matrix)+(W.card:ℝ)*C*Real.exp (-c*(r:ℝ)) := by
  let B := 2*(2+10*M)
  let v := 1+20*M*Real.exp 1
  obtain ⟨C,c,hC,hc,hh⟩ := exterior_doubled_cut_from_real_time.{uIdle,0}
    (D:=B) (ν:=v) (by unfold B; positivity) (by unfold v; positivity)
  refine ⟨3*C,c,by positivity,hc,?_⟩
  intro K g hKg L b W D r hr hPad a _ _ _ J hJ ρ Q R p
  have hQ : Q.IsHermitian := physicalEmbedding_hermitian J (hamiltonian_isHermitian L b K g)
  have hR : R.IsHermitian := physicalEmbedding_hermitian J
    (isHermitian_spinInteriorHamiltonian (bonds L b) D K g)
  have hp (i : W×Fin 3) : (p i).IsHermitian :=
    physicalEmbedding_hermitian J (pauliProposals_isHermitian L _)
  have hn (i : W×Fin 3) : ‖p i‖≤1 :=
    (NonUnitalStarAlgHom.norm_map J hJ _).trans_le (norm_pauliProposals_spectral_le ..)
  have hRT (i : W×Fin 3) (t : ℝ) :
      ‖heisenbergTime Q (p i) t-heisenbergTime R (p i) t‖≤
        B*min 1 (Real.exp (-((r:ℝ)-1)+v*|t|)) := by
    have h := exterior_common_collar_pauli_clock b K g D i.1 r hr (hPad i.1 i.1.property)
      J hJ 0 Matrix.isHermitian_zero (fun _ _=>Commute.zero_left _) i.2 t
    change ‖heisenbergTime (Q+0) (p i) t-heisenbergTime R (p i) t‖≤_ at h
    rw [add_zero] at h
    apply h.trans
    apply exterior_increase_history_bound (D:=2*(2+10*max |K| |g|))
      (v:=1+20*(max |K| |g|)*Real.exp 1) (by positivity)
    · unfold B
      linarith only [hKg]
    · unfold v
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hKg (by norm_num)) (Real.exp_pos 1).le)
  let G := (gaussianVectorGenerator hQ p).toContinuousLinearMap
  let H := (gaussianVectorGenerator hR p).toContinuousLinearMap
  have hGH : ‖G-H‖≤(Fintype.card (W×Fin 3):ℝ)*C*Real.exp (-c*(r:ℝ)) :=
    (hh hQ hR p hp hn r hRT).1
  let Y := CFC.sqrt ρ.matrix
  let x := gaussianVectorizeEquiv a Y
  have hx : ‖x‖=1 := by
    unfold x
    rw [exterior_gaussianVec_norm_eq_HS]
    exact exterior_faithful_sqrt_hs ρ
  have hE₁ : -(inner ℂ x (G x)).re=gaussianParentForm Q p Y :=
    exterior_tilt_vector_parent_energy hQ p hp Y
  have hE₂ : -(inner ℂ x (H x)).re=gaussianParentForm R p Y :=
    exterior_tilt_vector_parent_energy hR p hp Y
  have hForm : gaussianParentForm Q p Y-gaussianParentForm R p Y≤‖G-H‖ := by
    rw [←hE₁,←hE₂]
    have hN : ‖inner ℂ x ((H-G) x)‖≤‖H-G‖ := by
      refine (norm_inner_le_norm x _).trans ?_
      rw [hx,one_mul]
      exact ((H-G).le_opNorm x).trans_eq (by rw [hx,mul_one])
    have hf := (Complex.re_le_norm _).trans hN
    rw [norm_sub_rev] at hf
    simp only [sub_apply,inner_sub_right,Complex.sub_re] at hf
    linarith only [hf]
  have hTail : ‖G-H‖≤(W.card:ℝ)*(3*C)*Real.exp (-c*(r:ℝ)) := hGH.trans_eq
    (by simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]; ring)
  linarith only [hForm,hTail]

end TFIMCKG
