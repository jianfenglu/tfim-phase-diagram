module
public import TFIMCKG.ExteriorRegionalIdleLocalClock
public import TFIMCKG.ExteriorTheorem41

/-! Faithful-regional variational estimate with a passive reference.
The physical coefficients can be embedded, but the joint input and
its exact compressed outside marginal are never required to factor. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker BigOperators
variable {o : Type*} [Fintype o] [DecidableEq o] [Nonempty o]

theorem exterior_regional_variational_faithful
    (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g : ℝ)
    (J : SpinCutMatrix (Site L) →⋆ₐ[ℂ] Matrix (SpinConfig B×o) (SpinConfig B×o) ℂ)
    (hJ : Function.Injective J)
    (hJin : ∀ X : SpinCutMatrix B, J (spinEmbedInterior B X)=physicalIdleEmbedding (m:=o) X)
    (hExt : ∃ V : Matrix o o ℂ, J (hamiltonian L b K g)=
      J (exteriorTouchedHamiltonian L b B K g)+(1:SpinCutMatrix B)⊗ₖV)
    (ρ τ : FaithfulDensityMatrix (SpinConfig B×o))
    (hτ : exteriorPartialTrace τ.matrix=exteriorPartialTrace ρ.matrix)
    {δ t ζ : ℝ} (hd : 0<δ) (hd₁ : δ<1) (ht : 0<t) (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    let Q := J (hamiltonian L b K g)
    let hQ : Q.IsHermitian := physicalEmbedding_hermitian J (hamiltonian_isHermitian L b K g)
    let p (j : B×Fin 3) := J (exteriorTFIMRegionalProposal L B j)
    let E := gaussianParentForm Q p (CFC.sqrt ρ.matrix)
    let N := (3*(B.card:ℝ))*exteriorRegionalEnergyUniform
    let d := (2:ℝ)^B.card
    let v := 2*Real.sqrt (16*(Real.log (2+d^2/δ))^4+384)
    let u := (10*max |K| |g|)^2*(B.card:ℝ)*((B.card:ℝ)+1)
    let c := Real.exp (exteriorClockLocalExponent K g * (exteriorClockSize B.card ζ)^2+2*Real.pi* |t|)
    umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ)≤
      (-(1-δ)*Real.log (1-δ)-δ*Real.log δ+2*δ*Real.log d+2*δ*(5*max |K| |g| *(B.card:ℝ))) +
      (1+d)*(2*d^2*((ζ+c*Real.sqrt (2*E+4*δ*N))/t+t*(u+v))) := by
  intro Q hQ p E N d v u c
  let H := J (exteriorTouchedHamiltonian L b B K g)
  obtain ⟨V,hQV⟩ := hExt
  have hu₀ : 0≤u := by unfold u;positivity
  have hc : 0≤c := Real.exp_nonneg _
  have hp (j : B×Fin 3) : (p j).IsHermitian :=
    physicalEmbedding_hermitian J (pauliProposals_isHermitian L _)
  have hu (j : B×Fin 3) : ‖p j‖≤1 := by
    unfold p
    rw [NonUnitalStarAlgHom.norm_map J hJ]
    exact norm_pauliProposals_spectral_le L _ _
  have hdCard : (Fintype.card (SpinConfig B):ℝ)=d := by simp [d,SpinConfig]
  have hnCard : (Fintype.card (B×Fin 3):ℝ)=3*(B.card:ℝ) := by simp [mul_comm]
  have Hbound : ‖H‖≤5*max |K| |g| *(B.card:ℝ) := by
    unfold H
    rw [NonUnitalStarAlgHom.norm_map J hJ]
    exact exterior_touched_hamiltonian_norm L b B K g
  have hAd (X : SpinCutMatrix B) (hX : ‖X‖≤1) :
      let A := physicalIdleEmbedding (m:=o) X
      ‖Q*(Q*A-A*Q)-(Q*A-A*Q)*Q‖≤u := by
    intro A
    let Q₀ := hamiltonian L b K g
    let X₀ := spinEmbedInterior B X
    have hXn : ‖X₀‖≤1 := by
      rw [←exteriorRegisterReindex_norm (spinRegisterSplit B) X₀,exterior_reindex_idle B X]
      exact (NonUnitalStarAlgHom.norm_map
        (physicalIdleEmbedding (n:=SpinConfig B) (m:=SpinConfig (SpinOutside B)))
        physicalIdleEmbedding_injective X).trans_le hX
    have h := exterior_tfim_ad_growth L b K g 2 B X₀ (spinEmbedInterior_mem B X)
    simp only [pow_succ,pow_zero,one_mul,Module.End.mul_apply,exteriorAd_apply] at h
    have hP : ((B.card.ascFactorial 2:ℕ):ℝ)=(B.card:ℝ)*((B.card:ℝ)+1) := by
      simp only [Nat.ascFactorial_succ,Nat.ascFactorial_zero,Nat.mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    let Z := Q₀*(Q₀*X₀-X₀*Q₀)-(Q₀*X₀-X₀*Q₀)*Q₀
    change ‖Z‖≤_ at h
    have hAZ : J Z=Q*(Q*A-A*Q)-(Q*A-A*Q)*Q := by
      simp only [Z,map_sub,map_mul,Q,Q₀,X₀,hJin,A]
    rw [←hAZ,NonUnitalStarAlgHom.norm_map J hJ]
    have hD := h.trans (mul_le_of_le_one_right (by positivity) hXn)
    simpa [hP,pow_two,mul_assoc,u] using hD
  have hM (X : SpinCutMatrix B) (hX : ‖X‖≤1) :=
    exterior_regional_idle_local_modular_mismatch L B b K g t J hJ
      (exteriorMixture ρ δ hd hd₁.le) (spinEmbedInterior B X)
      (spinEmbedInterior_mem B X)
      (by
        rw [←exteriorRegisterReindex_norm (spinRegisterSplit B),exterior_reindex_idle]
        exact (NonUnitalStarAlgHom.norm_map
          (physicalIdleEmbedding (n:=SpinConfig B) (m:=SpinConfig (SpinOutside B)))
          physicalIdleEmbedding_injective X).trans_le hX) hζ hζ₁
  have F := exterior_variational_flow ρ τ hτ hQ H V hQV p hp hu hd hd₁ ht hζ.le hc hu₀ hAd
    (fun X hX => by
      have h := hM X hX
      change cutHSNorm (exteriorMismatchLinear Q (exteriorMixture ρ δ hd hd₁.le) t
        (J (spinEmbedInterior B X)))≤_ at h
      rw [hJin] at h
      exact h)
  dsimp only at F
  rw [hdCard,hnCard] at F
  have hN : (3*(B.card:ℝ))*(‖(gaussianNormalization:ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2))^2 *
      (∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2) *
      (∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi) * |v|)) = N := by
    unfold N exteriorRegionalEnergyUniform exteriorClockProposalScale
    ring
  rw [hN] at F
  apply F.trans
  apply add_le_add _ le_rfl
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left Hbound (by positivity)

theorem exterior_regional_variational_tuned_faithful
    (L : ℕ) (B : Finset (Site L)) (bnd : Boundary) (K g : ℝ)
    (J : SpinCutMatrix (Site L) →⋆ₐ[ℂ] Matrix (SpinConfig B×o) (SpinConfig B×o) ℂ)
    (hJ : Function.Injective J)
    (hJin : ∀ X : SpinCutMatrix B, J (spinEmbedInterior B X)=physicalIdleEmbedding (m:=o) X)
    (hExt : ∃ V : Matrix o o ℂ, J (hamiltonian L bnd K g)=
      J (exteriorTouchedHamiltonian L bnd B K g)+(1:SpinCutMatrix B)⊗ₖV)
    (ρ τ : FaithfulDensityMatrix (SpinConfig B×o))
    (hτ : exteriorPartialTrace τ.matrix=exteriorPartialTrace ρ.matrix)
    {η : ℝ} (hη : 0<η) (hη₁ : η≤1) :
    let Q := J (hamiltonian L bnd K g)
    let hQ : Q.IsHermitian := physicalEmbedding_hermitian J (hamiltonian_isHermitian L bnd K g)
    let p (j : B×Fin 3) := J (exteriorTFIMRegionalProposal L B j)
    umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ)≤
      η+Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)*
        Real.sqrt (gaussianParentForm Q p (CFC.sqrt ρ.matrix)) := by
  intro Q hQ p
  let n := B.card
  let C := exteriorVarEnvelope K g
  let H := 5*max |K| |g|
  let U := (10*max |K| |g|)^2
  let N₀ := 3*exteriorRegionalEnergyUniform
  let q := exteriorClockLocalExponent K g
  let b := exteriorClockSize n η
  let a := exteriorVarLambda C
  let M := exteriorVarM C
  let δ := exteriorVarδ C b
  let t := exteriorVart C b
  let ζ := exteriorVarζ C b
  let d := (2:ℝ)^n
  let v := 2*Real.sqrt (16*(Real.log (2+d^2/δ))^4+384)
  let u := U*(n:ℝ)*((n:ℝ)+1)
  let c := Real.exp (q*(exteriorClockSize n ζ)^2+2*Real.pi*|t|)
  let R := -(1-δ)*Real.log (1-δ)-δ*Real.log δ+2*δ*Real.log d+2*δ*(H*(n:ℝ))
  let P := (1+d)*(2*d^2)
  let E := gaussianParentForm Q p (CFC.sqrt ρ.matrix)
  let N := (3*(n:ℝ))*exteriorRegionalEnergyUniform
  have hE : 0≤E := gaussianParentForm_nonneg ..
  have hU : 0≤U := sq_nonneg _
  have hH : 0≤H := by unfold H;positivity
  have hN₀ : 0≤N₀ := mul_nonneg (by norm_num) exteriorRegionalEnergyUniform_nonneg
  have hN : 0≤N := by unfold N; have := exteriorRegionalEnergyUniform_nonneg;positivity
  have hC₀ : C = 1000+U+2*H+N₀+(2*Real.pi)+max 0 q := rfl
  have hC : 1≤C := by rw [hC₀]; linarith only [hU,hH,hN₀,Real.pi_pos,le_max_left 0 q]
  have hCU : 400+U≤C := by rw [hC₀]; linarith only [hU,hH,hN₀,Real.pi_pos,le_max_left 0 q]
  have hCH : 4+2*H≤C := by rw [hC₀]; linarith only [hU,hH,hN₀,Real.pi_pos,le_max_left 0 q]
  have hCN : N₀≤C := by rw [hC₀]; linarith only [hU,hH,hN₀,Real.pi_pos,le_max_left 0 q]
  have hCQ : q≤C := by rw [hC₀]; linarith only [hU,hH,hN₀,Real.pi_pos,le_max_right 0 q]
  have hCPi : 2*Real.pi≤C := by rw [hC₀]; linarith only [hU,hH,hN₀,le_max_left 0 q]
  obtain ⟨hb,hn,hl⟩ := exterior_clockSize_props n hη hη₁
  have hnb : 1+(n:ℝ)≤b := by unfold b exteriorClockSize; linarith only [hl]
  have hb0 : 0≤b := zero_le_one.trans hb
  have hA : 0≤a := zero_le_one.trans (exterior_var_lambda_domination hC).1
  obtain ⟨hδ,hδ₁,ht,ht₁,hζ,hζ₁⟩ := exterior_var_choices hC hb
  have hP : 0≤P := by unfold P d; positivity
  have hB : 0≤u+v := by unfold u v;positivity
  have hc : 0≤c := Real.exp_nonneg _
  have hP' : P≤Real.exp (5*b) := exterior_var_prefactor_exp n hb hn
  have hR' : R≤Real.exp (C+a+2*b-M*b^2) :=
    exterior_var_mixing_exp n hb hn hA hH hCH
  have hB' : u+v≤Real.exp (C+2*a+4*b) :=
    exterior_var_remainder_exp n hb hnb hA hU hCU
  have hSζ : exteriorClockSize n ζ≤(1+32*a)*b := by
    unfold exteriorClockSize ζ exteriorVarζ
    simp only [one_div,Real.log_inv,Real.log_exp]
    nlinarith only [hnb]
  have hSζ₀ : 0≤exteriorClockSize n ζ :=
    zero_le_one.trans (exterior_clockSize_props n hζ hζ₁).1
  have hc' : c≤Real.exp (C*(1+32*a)^2*b^2+C) := by
    unfold c
    apply Real.exp_le_exp.mpr
    rw [abs_of_pos ht]
    have hSq := pow_le_pow_left₀ hSζ₀ hSζ 2
    rw [mul_pow] at hSq
    have h1 := (mul_le_mul_of_nonneg_right hCQ (sq_nonneg (exteriorClockSize n ζ))).trans
      (mul_le_mul_of_nonneg_left hSq (zero_le_one.trans hC))
    have h2 := (mul_le_mul_of_nonneg_left ht₁ (by positivity : 0≤2*Real.pi)).trans (by simpa using hCPi)
    simpa only [mul_assoc] using add_le_add h1 h2
  have hN' : N≤Real.exp (C+b) := by
    have h : N=N₀*(n:ℝ) := by unfold N N₀; ring
    rw [h,Real.exp_add]
    exact mul_le_mul ((exterior_clock_le_exp _).trans (Real.exp_le_exp.mpr hCN))
      (hn.trans (exterior_clock_le_exp _)) (by positivity) (by positivity)
  have h4 : (4:ℝ)≤Real.exp 2 := by
    have h₂ : (2:ℝ)≤Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    calc
      _ = (2:ℝ)^2 := by norm_num
      _ ≤ (Real.exp 1)^2 := pow_le_pow_left₀ (by norm_num) h₂ 2
      _ = _ := by rw [←Real.exp_nat_mul];norm_num
  have hm' : Real.sqrt (4*δ*N)≤Real.exp (C+b-M*b^2/2) := by
    have hD : 4*δ*N≤Real.exp (2+C+b-M*b^2) := by
      calc
        _≤Real.exp 2*δ*Real.exp (C+b) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h4 hδ.le) hN' hN (by positivity)
        _=_ := by
          change Real.exp 2*Real.exp (-M*b^2)*Real.exp (C+b)=_
          rw [←Real.exp_add,←Real.exp_add]
          congr 1
          ring
    have hh : Real.exp (2+C+b-M*b^2)≤(Real.exp (C+b-M*b^2/2))^2 := by
      rw [←Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [hC,hb]
    exact (Real.sqrt_le_sqrt (hD.trans hh)).trans_eq (Real.sqrt_sq (Real.exp_nonneg _))
  have hηe : Real.exp (-b)≤η := by
    calc
      _ ≤ Real.exp (-Real.log (1/η)) := Real.exp_le_exp.mpr (by unfold b exteriorClockSize; linarith [Nat.cast_nonneg (α:=ℝ) n])
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by positivity)]; field_simp
  have hA' := (exterior_var_positive_budget hC hb hP hB hc (Real.sqrt_nonneg _) hP' hB' hR' hc' hm').trans hηe
  have hF := exterior_regional_variational_faithful L B bnd K g J hJ hJin hExt ρ τ hτ hδ hδ₁ ht hζ hζ₁
  have hD : umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ) ≤
      R+P*((ζ+c*Real.sqrt (2*E+4*δ*N))/t+t*(u+v)) := hF.trans_eq (by unfold P;ring)
  have hS := exterior_variational_accuracy_separation hP hc ht hE hN hδ.le hD hA'
  have hF' := exterior_var_energy_budget hC hb hP hc hP' hc'
  exact hS.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hF' (Real.sqrt_nonneg _)))

end TFIMCKG
