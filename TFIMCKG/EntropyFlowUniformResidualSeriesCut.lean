module
public import TFIMCKG.EntropyFlowUniformResidualSummand
public import TFIMCKG.EntropyFlowPolynomialLRKernel
public import TFIMCKG.TransportStretchedTail

/-! Power-16 locality of the actual centered residual operator series,
uniform on a coupling box under the physical decay and absorption inputs.
No uniform bound is deduced from compactness of pointwise constants. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 450000 in
private theorem entropyFlow_series_scalar_cut
    (d C₀ a c D E P : ℝ) (hd : 1≤d) (hC₀ : 0≤C₀) (ha : 0<a)
    (hc : 0<c) (hD : 0≤D) (hE : 0≤E) (hP : 0≤P) (r₀ : ℕ) (hr₀ : 2≤r₀) :
    ∃ C : ℝ,0≤C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Set ι)
      (T : ℕ→(ExteriorSpinHilbert ι→L[ℂ]ExteriorSpinHilbert ι)),
    ‖T 0‖≤P →
    (∀j,‖T (j+1)‖≤(D+(j:ℝ)*E*P)*Real.exp (-c*(regionalExpansionScale r₀ j:ℝ))) →
    ∀ ℓ : ℕ,
    (∀j, d*(1+(regionalExpansionScale r₀ j:ℝ))^4≤(ℓ:ℝ) → ∃ U,
      exteriorDoubledLocalCLM S U ∧ ‖T j-U‖≤C₀*P*(1+(ℓ:ℝ))^2*Real.exp (-a*(ℓ:ℝ))) →
    ∃ U, exteriorDoubledLocalCLM S U ∧ (ℓ=0 → U=0) ∧
      ‖(∑'j,T j)-U‖≤C*entropyFlowLRWeight 16 (ℓ:ℝ) := by
  classical
  let b₀ := c/2
  let N₀ := D+(2/c)*E*P
  have hb : 0<b₀ := by unfold b₀; positivity
  have hn : 0≤N₀ := by unfold N₀; positivity
  let q := 1-Real.exp (-b₀)
  have hq : 0<q := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  let d₁ := d^(1/20:ℝ)
  have hd₀ : 0<d := zero_lt_one.trans_le hd
  have hd₁ : 0<d₁ := Real.rpow_pos_of_pos hd₀ _
  obtain ⟨F,hF,hFx⟩ := transport_stretched_to_power a 1 ha (by norm_num) 19
  obtain ⟨G,hG,hGx⟩ := transport_stretched_to_power (b₀/d₁) (1/20)
    (div_pos hb hd₁) (by norm_num) 16
  let K₀ := C₀*P*F + N₀*Real.exp b₀/q*G
  let J := P+N₀/q
  let H := d*(1+(r₀:ℝ))^4
  let K₁ := J*(1+H)^16
  have hK₀ : 0≤K₀ := by unfold K₀; positivity
  have hJ : 0≤J := by unfold J; positivity
  have hK₁ : 0≤K₁ := by unfold K₁ H; positivity
  refine ⟨K₀+K₁,add_nonneg hK₀ hK₁,?_⟩
  intro ι _ _ S T h0 hT ℓ hCut
  let R := regionalExpansionScale r₀
  have hS (j : ℕ) : ‖T (j+1)‖≤N₀*Real.exp (-b₀*(R j:ℝ)) := by
    exact (hT j).trans (entropyFlow_linear_scale_absorb c D E P hc hD hE hP r₀ hr₀ j)
  have hSumm := entropyFlow_residual_majorant_summable r₀ hr₀ N₀ b₀ hn hb T hS
  have hGsum : Summable (fun j : ℕ=>Real.exp (-b₀*(R j:ℝ))) :=
    Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hb) (fun j=>by
      have h := regionalExpansionScale_lower r₀ hr₀ j
      exact_mod_cast (show j≤R j by dsimp [R]; omega))
  have hNorm : ‖∑'j,T j‖≤J := by
    apply (norm_tsum_le_tsum_norm hSumm).trans
    rw [←hSumm.sum_add_tsum_nat_add 1,Finset.sum_range_one]
    change ‖T 0‖+(∑' j,‖T (j+1)‖)≤J
    have ht : (∑'j,‖T (j+1)‖)≤N₀/q := by
      apply (((summable_nat_add_iff 1).mpr hSumm).tsum_le_tsum hS (hGsum.mul_left N₀)).trans
      rw [tsum_mul_left]
      have hh := entropyFlow_fifth_exponential_tail r₀ hr₀ 0 b₀ hb
      simp only [zero_add] at hh
      have hf : Real.exp (-b₀*(R 0:ℝ))≤1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (Nat.cast_nonneg _))
      apply (mul_le_mul_of_nonneg_left hh hn).trans
      rw [←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hq.le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hf hn
    exact add_le_add h0 ht
  have hw : 0≤entropyFlowLRWeight 16 (ℓ:ℝ) := entropyFlowLRWeight_nonneg _ _ (Nat.cast_nonneg _)
  by_cases hl : H≤(ℓ:ℝ)
  · let δ := C₀*P*(1+(ℓ:ℝ))^2*Real.exp (-a*(ℓ:ℝ))
    have hδ : 0≤δ := by unfold δ; positivity
    let U (j : ℕ) : ExteriorSpinHilbert ι →L[ℂ] ExteriorSpinHilbert ι :=
      if hj : d*(1+(regionalExpansionScale r₀ j:ℝ))^4≤(ℓ:ℝ) then (hCut j hj).choose else 0
    have hU (j : ℕ) (hj : d*(1+(regionalExpansionScale r₀ j:ℝ))^4≤(ℓ:ℝ)) :
        exteriorDoubledLocalCLM S (U j) ∧ ‖T j-U j‖≤δ := by
      simpa only [U,dite_eq_left hj,δ] using (hCut j hj).choose_spec
    change d*(1+(r₀:ℝ))^4≤(ℓ:ℝ) at hl
    obtain ⟨V,hV,he⟩ := entropyFlow_residual_fifth_shell (ι:=ι) S
      r₀ hr₀ d hd ℓ hl T U N₀ b₀ δ hn hb hδ hS hU
    have h₁ : ((ℓ:ℝ)+1)*δ≤C₀*P*F*entropyFlowLRWeight 16 (ℓ:ℝ) := by
      have hf := hFx ℓ
      rw [Real.rpow_one] at hf
      have hh : ((ℓ:ℝ)+1)*δ =
          ((C₀*P)*(1+(ℓ:ℝ))^3)*Real.exp (-a*(ℓ:ℝ)) := by unfold δ; ring
      rw [hh]
      apply (mul_le_mul_of_nonneg_left hf (show 0≤(C₀*P)*(1+(ℓ:ℝ))^3 by positivity)).trans_eq
      unfold entropyFlowLRWeight
      have he : (1+(ℓ:ℝ))^19=(1+(ℓ:ℝ))^3*(1+(ℓ:ℝ))^16 := by rw [←pow_add]
      rw [he]
      field_simp
    have h₂ : N₀*Real.exp b₀*Real.exp (-b₀*(((ℓ:ℝ)/d)^(1/20:ℝ)))/q≤
        (N₀*Real.exp b₀/q)*G*entropyFlowLRWeight 16 (ℓ:ℝ) := by
      rw [Real.div_rpow (Nat.cast_nonneg _) hd₀.le]
      change N₀*Real.exp b₀*Real.exp (-b₀*((ℓ:ℝ)^(1/20:ℝ)/d₁))/q≤_
      have hg := hGx ℓ
      rw [show -b₀*((ℓ:ℝ)^(1/20:ℝ)/d₁)=-(b₀/d₁)*(ℓ:ℝ)^(1/20:ℝ) by ring]
      calc
        _ = (N₀*Real.exp b₀/q)*Real.exp (-(b₀/d₁)*(ℓ:ℝ)^(1/20:ℝ)) := by ring
        _ ≤ (N₀*Real.exp b₀/q)*(G/(1+(ℓ:ℝ))^16) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
        _ = _ := by unfold entropyFlowLRWeight; ring
    have hH : 0<H := by unfold H; positivity
    refine ⟨V,hV,(fun hzero=>False.elim (by subst ℓ; norm_num at hl; linarith)),he.trans ((add_le_add h₁ h₂).trans ?_)⟩
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK₁) hw
  · have hcast : (ℓ:ℝ)≤H := le_of_not_ge hl
    have hSmall : J≤K₁*entropyFlowLRWeight 16 (ℓ:ℝ) := by
      unfold K₁ entropyFlowLRWeight
      rw [mul_one_div]
      apply (le_div_iff₀ (by positivity)).mpr
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith only [hcast]) 16) hJ
    refine ⟨0,⟨0,(spinDoubledAlgebra S).zero_mem,fun X=>by simp⟩,fun _=>rfl,?_⟩
    rw [sub_zero]
    exact hNorm.trans (hSmall.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₀) hw))


set_option maxHeartbeats 450000 in
theorem entropyFlow_uniform_residual_series_power16 (M A c D E P : ℝ)
    (hM : 0≤M) (hc : 0<c) (hD : 0≤D) (hE : 0≤E) (hP : 0≤P) (r₀ : ℕ) (hr₀ : 2≤r₀) :
    ∃ C : ℝ, 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M →
      ∀ (L : ℕ) (b : Boundary) (x : Site L) (o : SpinCutMatrix (Site L)),
    ‖o‖≤P → o∈spinCutAlgebra (spinLightConeBall b x r₀:Set _) →
    let R := regionalExpansionScale r₀
    let Φ j := (regionalResidualChannel b K g A x r₀ j : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
    (∀j,‖Φ j o‖≤D*Real.exp (-c*(R j:ℝ))) →
    (∀j k,k<j → ∀Y,‖Φ j (Φ k Y)-Φ j Y‖≤(E*Real.exp (-c*(R j:ℝ)))*‖Y‖) →
    ∀ ℓ : ℕ, ∃ U : EntropyFlowSpinOp L, exteriorDoubledLocalCLM (spinLightConeBall b x ℓ:Set _) U ∧
      (ℓ=0 → U=0) ∧ ‖(∑'j,entropyFlowTFIMResidualOperator L b K g A x r₀ j o)-U‖≤
        C*entropyFlowLRWeight 16 (ℓ:ℝ) := by
  classical
  obtain ⟨d,C₀,a,hd,hC₀,ha,hCut⟩ := entropyFlow_uniform_residual_summand_cut M A hM
  obtain ⟨C,hC,hSeries⟩ := entropyFlow_series_scalar_cut d C₀ a c D E P hd hC₀ ha hc hD hE hP r₀ hr₀
  refine ⟨C,hC,?_⟩
  intro K g hKg L b x o hon ho R Φ hMix hAbs ℓ
  let T (j : ℕ) : EntropyFlowSpinOp L := entropyFlowTFIMResidualOperator L b K g A x r₀ j o
  have hNorm (j : ℕ) : ‖T (j+1)‖≤(D+(j:ℝ)*E*P)*Real.exp (-c*(regionalExpansionScale r₀ j:ℝ)) := by
    have h := (entropyFlowTFIMResidualOperator_norm L b K g A x r₀ (j+1) o).trans
      ((tfimRegional_residual_decomposition L b K g A c hc x r₀ hr₀ o D E hD hE hMix hAbs).1 j)
    apply h.trans
    gcongr
  refine hSeries (Site L) (spinLightConeBall b x ℓ : Set (Site L)) T
    ((entropyFlowTFIMResidualOperator_norm L b K g A x r₀ 0 o).trans hon) hNorm ℓ ?_
  intro j hj
  obtain ⟨U,hU,hE⟩ := hCut K g hKg L b x r₀ hr₀ o ho j ℓ hj
  refine ⟨U,hU,hE.trans ?_⟩
  gcongr

end TFIMCKG
