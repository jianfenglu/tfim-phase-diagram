module
public import TFIMCKG.ExteriorVariationalEnvelopes
public import TFIMCKG.ExteriorSingularVariational

/-! Theorem 4.1 for the original two-dimensional TFIM Gaussian sampler.
The pairwise form is stronger than a separate existence statement for
one competitor; it applies to every state with the same exterior. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

def exteriorVarEnvelope (K g : ℝ) : ℝ :=
  1000+(10*max |K| |g|)^2+2*(5*max |K| |g|)+3*exteriorRegionalEnergyUniform+
    (2*Real.pi)+max 0 (exteriorClockLocalExponent K g)

def exteriorVarFinalConstant (K g : ℝ) : ℝ :=
  let C := exteriorVarEnvelope K g
  C*(1+32*exteriorVarLambda C)^2+C+16*exteriorVarLambda C+6

theorem exterior_tfim_variational_tuned_faithful
    (L : ℕ) (B : Finset (Site L)) (bnd : Boundary) (K g : ℝ)
    (ρ τ : FaithfulDensityMatrix (SpinConfig B × SpinConfig (SpinOutside B)))
    (hτ : exteriorPartialTrace τ.matrix=exteriorPartialTrace ρ.matrix)
    {η : ℝ} (hη : 0<η) (hη₁ : η≤1) :
    let e := spinRegisterSplit B
    let Q := exteriorRegisterReindex e (hamiltonian L bnd K g)
    let hQ : Q.IsHermitian := physicalEmbedding_hermitian
      (exteriorRegisterReindex e).toStarAlgHom (hamiltonian_isHermitian L bnd K g)
    let p (j : B×Fin 3) := exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)
    umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ)≤
      η+Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)*
        Real.sqrt (gaussianParentForm Q p (CFC.sqrt ρ.matrix)) := by
  intro e Q hQ p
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
  have hF := exterior_tfim_variational_faithful L B bnd K g ρ τ hτ hδ hδ₁ ht hζ hζ₁
  have hD : umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ) ≤
      R+P*((ζ+c*Real.sqrt (2*E+4*δ*N))/t+t*(u+v)) := hF.trans_eq (by unfold P;ring)
  have hS := exterior_variational_accuracy_separation hP hc ht hE hN hδ.le hD hA'
  have hF' := exterior_var_energy_budget hC hb hP hc hP' hc'
  exact hS.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hF' (Real.sqrt_nonneg _)))

theorem exterior_tfim_theorem41
    (L : ℕ) (B : Finset (Site L)) (bnd : Boundary) (K g : ℝ)
    (ρ τ : Matrix (SpinConfig B × SpinConfig (SpinOutside B)) (SpinConfig B × SpinConfig (SpinOutside B)) ℂ)
    (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef) (hρt : ρ.trace=1) (hτt : τ.trace=1)
    (hm : exteriorPartialTrace τ=exteriorPartialTrace ρ)
    {η : ℝ} (hη : 0<η) (hη₁ : η≤1) :
    let e := spinRegisterSplit B
    let Q := exteriorRegisterReindex e (hamiltonian L bnd K g)
    let hQ : Q.IsHermitian := physicalEmbedding_hermitian
      (exteriorRegisterReindex e).toStarAlgHom (hamiltonian_isHermitian L bnd K g)
    let p (j : B×Fin 3) := exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)
    exteriorEntropyClosed ρ (gibbsDensity Q hQ)-exteriorEntropyClosed τ (gibbsDensity Q hQ)≤
      η+Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)*
        Real.sqrt (gaussianParentForm Q p (CFC.sqrt ρ)) := by
  intro e Q hQ p
  have hp (j : B×Fin 3) : (p j).IsHermitian :=
    physicalEmbedding_hermitian (exteriorRegisterReindex e).toStarAlgHom (pauliProposals_isHermitian L _)
  exact exterior_singular_variational_extension hQ p hp (gibbsDensity Q hQ) η
    (Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2))
    (fun r s h => exterior_tfim_variational_tuned_faithful L B bnd K g r s h hη hη₁)
    ρ τ hρ hτ hρt hτt hm

end TFIMCKG
