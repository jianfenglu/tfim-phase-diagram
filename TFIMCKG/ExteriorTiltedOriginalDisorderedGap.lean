module
public import TFIMCKG.ExteriorTiltedGapPhysicalAbsorb
public import TFIMCKG.GaussianExactGap

/-! Uniform original strict-disordered CKG L² gap. The chosen cutoff is
finite before the lattice is chosen, with an actual quartic heat clock.
Not MLSI, which requires relative-entropy dissipation for all inputs. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 3000000 in
theorem exterior_tilted_original_disordered_gap_cubic
    (K g C ξ : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS) :
    ∃ gap : ℝ,0<gap ∧ ∀ (L : ℕ) (b : Boundary) (u : ℝ),u∈Icc (0:ℝ) 1 →
      let Q := hamiltonian L b (disorderedManuscriptK K u) (disorderedManuscriptG g u)
      let hQ := hamiltonian_isHermitian L b (disorderedManuscriptK K u) (disorderedManuscriptG g u)
      let Ω := gaussianVectorizeEquiv _ (gibbsSqrt Q hQ)
      ∀ Y : SpinCutMatrix (Site L),inner ℂ Ω (gaussianVectorizeEquiv _ Y)=0 →
        gap*‖gaussianVectorizeEquiv _ Y‖^2≤gaussianParentForm Q (pauliProposals L) Y := by
  obtain ⟨k₀,P,β,CL,α,m,R₀,hk₀,hP,hβ,hCL,hα,hm,hProp⟩ :=
    exterior_tilted_cubic_prop64_with_LR K g C ξ hK hg hC hξ hBG hDSS
  -- The filter clock need not equal the transport-series prefactor;
  -- both are genuine Gaussian heats of the same Hamiltonian.
  obtain ⟨k,hk,hHeat⟩ := disorderedManuscript_heatCeiling K g
  obtain ⟨D,hD,hAbs⟩ := exterior_tilted_gap_physical_absorb
  let M := max K g
  have hM : 0≤M := hK.trans (le_max_left ..)
  obtain ⟨Q,c,hQ,hc,hCut⟩ := exterior_tilted_gap_coarse_cut M k CL α hM hk hCL hα
  obtain ⟨S₁,hS₁,hP₁⟩ := transport_stretched_to_power β (1/4) hβ (by norm_num) 17
  obtain ⟨S₂,hS₂,hP₂⟩ := transport_stretched_to_power (1/4) (1/4)
    (by norm_num) (by norm_num) 17
  let S := 2*P*S₁+8*Real.exp (1/2:ℝ)*S₂
  have hS : 0≤S := by unfold S; positivity
  let W₀ := max 8 ⌈(64*(k+1)/c)⌉₊
  let H := ((W₀:ℝ)+1)^4*S+Q
  have hH : 0≤H := by unfold H; positivity
  let R : ℕ := max (max R₀ 1) ⌈2*D*H⌉₊
  let W := exteriorTiltGapCoarseRadius k c R
  let t := exteriorTiltAbsorptionClock k R
  let ε := H/(1+(R:ℝ))
  let B := (((2*R+1)^2:ℕ):ℝ)
  have ht : 0<t := Real.exp_pos _
  have hB : 0<B := by unfold B; positivity
  have hε : 0≤ε := by unfold ε; positivity
  have hR : R₀≤R := (le_max_left ..).trans (le_max_left ..)
  have hR₁ : 1≤R := (le_max_right ..).trans (le_max_left ..)
  have hDε : D*ε≤1/2 := by
    have hh : 2*D*H≤(R:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (max R₀ 1) ⌈2*D*H⌉₊)
    unfold ε
    rw [←mul_div_assoc]
    exact (div_le_iff₀ (by positivity : 0<1+(R:ℝ))).mpr (by linarith only [hh])
  have hRroot : Real.sqrt (Real.sqrt (R:ℝ))≤(R:ℝ) := by
    have hR' : 1≤(R:ℝ) := by exact_mod_cast hR₁
    have hs : (R:ℝ)≤(R:ℝ)^2 := by
      nlinarith only [mul_nonneg (show 0≤(R:ℝ)-1 by linarith only [hR']) (Nat.cast_nonneg (α:=ℝ) R)]
    have hh : Real.sqrt (R:ℝ)≤(R:ℝ) := (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg _,hs⟩
    exact (Real.sqrt_le_sqrt hh).trans hh
  have hRootEq : Real.sqrt (Real.sqrt (R:ℝ))=(R:ℝ)^(1/4:ℝ) := by
    simp only [Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg (α:=ℝ) R)]
    norm_num
  have hSmall : 2*(P*Real.exp (-β*Real.sqrt (Real.sqrt (R:ℝ))))+
      8*Real.exp (1/2:ℝ)*Real.exp (-(R:ℝ)/4)≤S/(1+(R:ℝ))^17 := by
    have he : Real.exp (-(R:ℝ)/4)≤Real.exp (-(1/4:ℝ)*(R:ℝ)^(1/4:ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [←hRootEq]
      linarith only [hRroot]
    rw [hRootEq]
    calc
      _ ≤ 2*(P*(S₁/(1+(R:ℝ))^17))+8*Real.exp (1/2:ℝ)*(S₂/(1+(R:ℝ))^17) := by
        gcongr
        · exact hP₁ R
        · exact he.trans (hP₂ R)
      _ = _ := by unfold S; ring
  have hWR : R≤W := by
    have hD₀ : 1≤W₀ := by unfold W₀; omega
    have hp : R+1≤(R+1)^4 := by
      simpa using Nat.pow_le_pow_right (by omega : 0<R+1) (show 1≤4 by norm_num)
    have hW : W₀*(R+1)^4=W := rfl
    exact (Nat.le_succ R).trans (hp.trans ((Nat.le_mul_of_pos_left ((R+1)^4) (by omega : 0<W₀)).trans_eq hW))
  have hW' : 1+(W:ℝ)≤((W₀:ℝ)+1)*(1+(R:ℝ))^4 := by
    have hWcast : (W:ℝ)=(W₀:ℝ)*(1+(R:ℝ))^4 := by
      unfold W exteriorTiltGapCoarseRadius W₀
      push_cast
      ring
    rw [hWcast]
    have hp : (1:ℝ)≤(1+(R:ℝ))^4 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) R])
    nlinarith only [hp]
  refine ⟨(4*t*B)⁻¹,by positivity,?_⟩
  intro L b u hu H₀ hH₀ Ω Y hY
  obtain ⟨U,hU₀,hU,hLR,hDefect⟩ := hProp L b
  let n i := exteriorTiltVacuumComplement (ι:=Site L) i
  let Pᵣ i := exteriorDoubledHeatEuclidean hH₀ (exteriorTFIMRegionalProposal L (spinLightConeBall b i R)) t
  let Dᵣ i := U u*n i*star (U u)
  let A i := n i*(star (U u)*Pᵣ i*U u)
  have hU₁ : star (U u)*U u=1 := (hU u hu).2.1
  have hU₂ : U u*star (U u)=1 := (hU u hu).2.2.1
  have hUΩ : U u (exteriorTiltProductONB (Site L) (0:ExcConfig (Site L)))=Ω := by
    rw [exterior_tilt_weyl_zero_gibbs]
    have he : hamiltonian L b (disorderedManuscriptK K 0) (disorderedManuscriptG g 0)=
        (0:SpinCutMatrix (Site L)) := exterior_tilt_manuscript_hamiltonian_zero L b K g
    have hG {X Z : SpinCutMatrix (Site L)} (hX : X.IsHermitian) (hZ : Z.IsHermitian) (he : X=Z) :
        gibbsSqrt X hX=gibbsSqrt Z hZ := by subst Z; rfl
    have h := (hU u hu).2.2.2
    change U u (gaussianVectorizeEquiv _ (gibbsSqrt
      (hamiltonian L b (disorderedManuscriptK K 0) (disorderedManuscriptG g 0))
      (hamiltonian_isHermitian L b (disorderedManuscriptK K 0) (disorderedManuscriptG g 0))))=Ω at h
    rw [hG (hamiltonian_isHermitian L b (disorderedManuscriptK K 0) (disorderedManuscriptG g 0))
      Matrix.isHermitian_zero he] at h
    exact h
  have hUop : ‖U u‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [exterior_tilt_norm_of_unitary_apply (U u) v hU₁,one_mul]
  have hUso : ‖star (U u)‖≤1 := (norm_star (U u)).trans_le hUop
  have hA (i : Site L) : ‖A i‖≤S/(1+(R:ℝ))^17 := by
    have hDᵣ := (exterior_tilted_physical_defect_cut b i 1 (by decide) U CL α u hCL hα
      hLR hu hU₁).2.2.1
    have hF := exterior_tilted_cor63_physical b i (disorderedManuscriptK K u) (disorderedManuscriptG g u)
      k hk (hHeat u hu) R (Dᵣ i) hDᵣ (P*Real.exp (-β*Real.sqrt (Real.sqrt (R:ℝ))))
      (by positivity) (hDefect i u hu R hR)
    have he : A i=star (U u)*(Dᵣ i*Pᵣ i)*U u := by
      unfold A Dᵣ
      simp only [←mul_assoc,hU₁,one_mul]
    rw [he]
    calc
      ‖star (U u)*(Dᵣ i*Pᵣ i)*U u‖ ≤ ‖star (U u)*(Dᵣ i*Pᵣ i)‖*‖U u‖ := norm_mul_le _ _
      _ ≤ ‖star (U u)*(Dᵣ i*Pᵣ i)‖ := mul_le_of_le_one_right (norm_nonneg _) hUop
      _ ≤ ‖star (U u)‖*‖Dᵣ i*Pᵣ i‖ := norm_mul_le _ _
      _ ≤ ‖Dᵣ i*Pᵣ i‖ := mul_le_of_le_one_left (norm_nonneg _) hUso
      _ ≤ _ := hF.trans hSmall
  have hApprox (i : Site L) (l : ℕ) :
      ∃ A₀,exteriorDoubledLocalCLM (spinLightConeBall b i l:Set (Site L)) A₀ ∧
        ‖A i-A₀‖≤ε/(1+(l:ℝ))^4 := by
    by_cases hl : W≤l
    · obtain ⟨A₀,hA₀,hError⟩ := hCut L b (disorderedManuscriptK K u) (disorderedManuscriptG g u)
        (exterior_tilt_cubic_path_param_bound K g hK hg.le u hu) i R l hl U u hu hU₁ hLR
      refine ⟨A₀,hA₀,hError.trans ?_⟩
      have hRl : (R:ℝ)≤(l:ℝ) := by exact_mod_cast hWR.trans hl
      have hden : 1+(R:ℝ)≤(1+(l:ℝ))^4 := by
        have hh : 1+(l:ℝ)≤(1+(l:ℝ))^4 := by
          simpa using pow_le_pow_right₀ (show 1≤1+(l:ℝ) by linarith only [Nat.cast_nonneg (α:=ℝ) l])
            (show 1≤(4:ℕ) by norm_num)
        exact (add_le_add le_rfl hRl).trans hh
      calc
        _ = (Q/(1+(l:ℝ))^4)/(1+(l:ℝ))^4 := by rw [div_div,←pow_add]
        _ ≤ ε/(1+(l:ℝ))^4 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          unfold ε
          apply (div_le_div_of_nonneg_left hQ (by positivity) hden).trans
          apply div_le_div_of_nonneg_right _ (by positivity)
          unfold H
          exact le_add_of_nonneg_left (mul_nonneg (by positivity) hS)
    · have hLocal : exteriorDoubledLocalCLM (spinLightConeBall b i l:Set (Site L)) (0:ExteriorLROp (Site L)) := by
        have hh := exterior_doubled_local_clm_one (spinLightConeBall b i l:Set (Site L))
        simpa only [sub_self] using exterior_doubled_local_clm_sub hh hh
      refine ⟨0,hLocal,?_⟩
      rw [sub_zero]
      apply (hA i).trans
      have hw : (l:ℝ)≤(W:ℝ) := by exact_mod_cast (le_of_not_ge hl)
      have hV : (1+(l:ℝ))^4≤((W₀:ℝ)+1)^4*(1+(R:ℝ))^16 := by
        have hh : 1+(l:ℝ)≤((W₀:ℝ)+1)*(1+(R:ℝ))^4 := (add_le_add le_rfl hw).trans hW'
        exact (pow_le_pow_left₀ (by positivity) hh 4).trans_eq (by ring)
      apply (le_div_iff₀ (by positivity : 0<(1+(l:ℝ))^4)).mpr
      calc
        _ ≤ (S/(1+(R:ℝ))^17)*(((W₀:ℝ)+1)^4*(1+(R:ℝ))^16) :=
          mul_le_mul_of_nonneg_left hV (by positivity)
        _ = (((W₀:ℝ)+1)^4*S)/(1+(R:ℝ)) := by field_simp <;> ring
        _ ≤ ε := by unfold ε H; exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hQ) (by positivity)
  have h := hAbs L b (disorderedManuscriptK K u) (disorderedManuscriptG g u)
    R t ht.le (U u) hU₁ hU₂ hUΩ ε hε hDε hApprox Y hY
  rw [←div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity)).mpr (h.trans_eq (by ring))

theorem exterior_tilted_original_disordered_gap
    (K g C ξ : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS) :
    ∃ gap : ℝ,0<gap ∧ ∀ (L : ℕ) (b : Boundary),
      let Q := hamiltonian L b K g
      let hQ := hamiltonian_isHermitian L b K g
      let Ω := gaussianVectorizeEquiv _ (gibbsSqrt Q hQ)
      ∀ Y : SpinCutMatrix (Site L),inner ℂ Ω (gaussianVectorizeEquiv _ Y)=0 →
        gap*‖gaussianVectorizeEquiv _ Y‖^2≤gaussianParentForm Q (pauliProposals L) Y := by
  obtain ⟨gap,hgap,h⟩ := exterior_tilted_original_disordered_gap_cubic K g C ξ hK hg hC hξ hBG hDSS
  refine ⟨gap,hgap,fun L b=>?_⟩
  have hK₁ : disorderedManuscriptK K 1=K := by
    norm_num [disorderedManuscriptK,disorderedCubicPositive,disorderedCubic]
  have hg₁ : disorderedManuscriptG g 1=g := by
    norm_num [disorderedManuscriptG,disorderedCubicPositive,disorderedCubic]
  let F (K g : ℝ) : Prop :=
    let Q := hamiltonian L b K g
    let hQ := hamiltonian_isHermitian L b K g
    let Ω := gaussianVectorizeEquiv _ (gibbsSqrt Q hQ)
    ∀Y : SpinCutMatrix (Site L),inner ℂ Ω (gaussianVectorizeEquiv _ Y)=0 →
      gap*‖gaussianVectorizeEquiv _ Y‖^2≤gaussianParentForm Q (pauliProposals L) Y
  change F K g
  have hh : F (disorderedManuscriptK K 1) (disorderedManuscriptG g 1) := h L b 1 (by norm_num)
  rwa [hK₁,hg₁] at hh

/-- The original generator's least positive doubled KMS rate, not merely
an abstract comparison constant. The empty square has no such eigenvalue. -/
theorem exterior_tilted_original_disordered_KMSGap
    (K g C ξ : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS) :
    ∃ gap : ℝ, 0<gap ∧ ∀ (L : ℕ) (b : Boundary), 0<L →
      gap ≤ tfimGaussianKMSGap L b K g := by
  obtain ⟨gap,hgap,h⟩ := exterior_tilted_original_disordered_gap K g C ξ hK hg hC hξ hBG hDSS
  refine ⟨gap,hgap,fun L b hL=>?_⟩
  apply (tfimGaussianKMSGap_characterization L b K g hL).2.2.2 gap
  intro x hx
  obtain ⟨Y,rfl⟩ := (gaussianVectorizeEquiv (SpinConfig (Site L))).surjective x
  exact (h L b Y hx).trans_eq
    (exterior_tilt_vector_parent_energy (hamiltonian_isHermitian L b K g)
      (pauliProposals L) (pauliProposals_isHermitian L) Y).symm

end TFIMCKG
