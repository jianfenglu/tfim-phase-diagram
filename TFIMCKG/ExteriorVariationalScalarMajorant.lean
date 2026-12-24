module
public import TFIMCKG.ExteriorVariationalTuning
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Numerical parameter balance for the variational estimate, separated
from finite-system operator identities. All envelopes are stated so
that only the local size (b) enters the final exponential. -/
@[expose] public noncomputable section
namespace TFIMCKG

def exteriorVarLambda (C : ℝ) : ℝ := 20000*(C+1)
def exteriorVarM (C : ℝ) : ℝ := Real.exp (exteriorVarLambda C)
def exteriorVarδ (C b : ℝ) : ℝ := Real.exp (-(exteriorVarM C)*b^2)
def exteriorVart (C b : ℝ) : ℝ := Real.exp (-(16*exteriorVarLambda C)*b)
def exteriorVarζ (C b : ℝ) : ℝ := Real.exp (-(32*exteriorVarLambda C)*b)

theorem exterior_var_lambda_domination {C : ℝ} (hC : 1≤C) :
    let a := exteriorVarLambda C
    let M := exteriorVarM C
    1≤a ∧ C≤a ∧
      C*(1+32*a)^2+2*C+16*a+10≤M/2 ∧ C+a+5≤M := by
  intro a M
  have ha : 1≤a := by unfold a exteriorVarLambda; linarith
  have hCa : C≤a := by unfold a exteriorVarLambda; linarith
  have ha0 : 0≤a := zero_le_one.trans ha
  have hC0 : 0≤C := zero_le_one.trans hC
  have ha2 : a≤a^2 := by nlinarith only [mul_nonneg ha0 (sub_nonneg.mpr ha)]
  have h1a2 : 1≤a^2 := ha.trans ha2
  have hA : (1+32*a)^2≤(33*a)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [ha]) 2
  have hA' := mul_le_mul_of_nonneg_left hA hC0
  have hCa2 : C≤C*a^2 := le_mul_of_one_le_right hC0 h1a2
  have hBig : C*(1+32*a)^2+2*C+16*a+10≤1120*(C+1)*a^2 := by
    nlinarith only [hA',hCa2,ha2,h1a2,mul_nonneg hC0 (sq_nonneg a)]
  have hCube : a^3/6≤M := by
    have h := Real.pow_div_factorial_le_exp a ha0 3
    norm_num at h ⊢
    exact h
  have hPow : 1120*(C+1)*a^2≤a^3/12 := by
    have h := mul_le_mul_of_nonneg_right (show 1120*(C+1)≤a/12 by
      unfold a exteriorVarLambda; linarith only [hC]) (sq_nonneg a)
    exact h.trans_eq (by ring)
  have hLast : C+a+5≤M := by
    have h := hBig.trans (hPow.trans (by linarith only [hCube] : a^3/12≤M/2))
    nlinarith only [h,ha,hC,mul_nonneg hC0 (sq_nonneg (1+32*a))]
  exact ⟨ha,hCa,hBig.trans (hPow.trans (by linarith only [hCube])),hLast⟩

theorem exterior_var_choices {C b : ℝ} (hC : 1≤C) (hb : 1≤b) :
    0<exteriorVarδ C b ∧ exteriorVarδ C b<1 ∧
      0<exteriorVart C b ∧ exteriorVart C b≤1 ∧
      0<exteriorVarζ C b ∧ exteriorVarζ C b≤1 := by
  have ha := (exterior_var_lambda_domination hC).1
  have ha0 : 0<exteriorVarLambda C := zero_lt_one.trans_le ha
  have hb0 : 0<b := zero_lt_one.trans_le hb
  unfold exteriorVarδ exteriorVart exteriorVarζ exteriorVarM
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by
    nlinarith only [mul_pos (Real.exp_pos (exteriorVarLambda C)) (sq_pos_of_pos hb0)]),
    Real.exp_pos _,Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg ha0.le hb0.le]),
    Real.exp_pos _,Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg ha0.le hb0.le])⟩

theorem exterior_var_positive_budget {C b P B R c m : ℝ} (hC : 1≤C) (hb : 1≤b)
    (hP : 0≤P) (hB : 0≤B) (hc : 0≤c) (hm : 0≤m)
    (hP' : P≤Real.exp (5*b))
    (hB' : B≤Real.exp (C+2*exteriorVarLambda C+4*b))
    (hR' : R≤Real.exp (C+exteriorVarLambda C+2*b-exteriorVarM C*b^2))
    (hc' : c≤Real.exp (C*(1+32*exteriorVarLambda C)^2*b^2+C))
    (hm' : m≤Real.exp (C+b-exteriorVarM C*b^2/2)) :
    R+P*(exteriorVarζ C b/exteriorVart C b+exteriorVart C b*B+(c/exteriorVart C b)*m)
        ≤Real.exp (-b) := by
  let a := exteriorVarLambda C
  let M := exteriorVarM C
  have hb0 : 0≤b := zero_le_one.trans hb
  have hb2 : b≤b^2 := by nlinarith only [mul_nonneg hb0 (sub_nonneg.mpr hb)]
  have hb21 : 1≤b^2 := hb.trans hb2
  obtain ⟨ha,hCa,hAM,hAM'⟩ := exterior_var_lambda_domination hC
  have haa : 0≤a := zero_le_one.trans ha
  have hCC : 0≤C := zero_le_one.trans hC
  have hM : 0≤M := Real.exp_nonneg _
  have hexit : Real.exp (-(3*b)) + Real.exp (-(3*b)) + Real.exp (-(3*b)) + Real.exp (-(3*b)) ≤
      Real.exp (-b) := by
    have h4 : (4:ℝ)≤Real.exp (2*b) := by
      have h₂ : (2:ℝ)≤Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
      calc
        _ = (2:ℝ)^2 := by norm_num
        _ ≤ (Real.exp 1)^2 := pow_le_pow_left₀ (by norm_num) h₂ 2
        _ = Real.exp 2 := by rw [←Real.exp_nat_mul];norm_num
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    calc
      _ = 4*Real.exp (-(3*b)) := by ring
      _ ≤ Real.exp (2*b)*Real.exp (-(3*b)) := mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
      _ = _ := by rw [←Real.exp_add];congr 1;ring
  have h₁ : R≤Real.exp (-(3*b)) := by
    refine hR'.trans (Real.exp_le_exp.mpr ?_)
    change C+a+2*b-M*b^2≤-(3*b)
    have hX := mul_le_mul_of_nonneg_right hAM' (sq_nonneg b)
    have hY := mul_le_mul_of_nonneg_left hb21 (show 0≤C+a by positivity)
    nlinarith only [hX,hY,hb2]
  have h₂ : P*(exteriorVarζ C b/exteriorVart C b)≤Real.exp (-(3*b)) := by
    unfold exteriorVarζ exteriorVart
    rw [←Real.exp_sub]
    refine (mul_le_mul_of_nonneg_right hP' (Real.exp_nonneg _)).trans ?_
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    change 5*b+(-(32*a)*b- -(16*a)*b)≤-(3*b)
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hb0,hb]
  have h₃ : P*(exteriorVart C b*B)≤Real.exp (-(3*b)) := by
    unfold exteriorVart
    refine (mul_le_mul hP' (mul_le_mul_of_nonneg_left hB' (Real.exp_nonneg _))
      (mul_nonneg (Real.exp_nonneg _) hB) (Real.exp_nonneg _)).trans ?_
    rw [←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    change 5*b+ (-(16*a)*b+(C+2*a+4*b))≤-(3*b)
    nlinarith only [hCa,mul_nonneg haa (sub_nonneg.mpr hb),mul_nonneg (sub_nonneg.mpr ha) hb0]
  have h₄ : P*((c/exteriorVart C b)*m)≤Real.exp (-(3*b)) := by
    unfold exteriorVart
    refine (mul_le_mul hP' (mul_le_mul (div_le_div_of_nonneg_right hc' (Real.exp_nonneg _)) hm'
      hm (by positivity)) (by positivity) (Real.exp_nonneg _)).trans ?_
    rw [←Real.exp_sub,←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    change 5*b+ ((C*(1+32*a)^2*b^2+C- -(16*a)*b)+(C+b-M*b^2/2)) ≤ -(3*b)
    have hX := mul_le_mul_of_nonneg_right hAM (sq_nonneg b)
    have hY := mul_le_mul_of_nonneg_left hb21 (show 0≤2*C by positivity)
    have hZ := mul_le_mul_of_nonneg_left hb2 (show 0≤16*a+9 by positivity)
    nlinarith only [hX,hY,hZ,hb2]
  have H := add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
  have he : R+P*(exteriorVarζ C b/exteriorVart C b+exteriorVart C b*B+(c/exteriorVart C b)*m) =
      (R+P*(exteriorVarζ C b/exteriorVart C b))+P*(exteriorVart C b*B)+P*((c/exteriorVart C b)*m) := by ring
  rw [he]
  exact H.trans hexit

theorem exterior_var_energy_budget {C b P c : ℝ} (hC : 1≤C) (hb : 1≤b)
    (hP : 0≤P) (hc : 0≤c)
    (hP' : P≤Real.exp (5*b))
    (hc' : c≤Real.exp (C*(1+32*exteriorVarLambda C)^2*b^2+C)) :
    P*c*Real.sqrt 2/exteriorVart C b ≤
      Real.exp ((C*(1+32*exteriorVarLambda C)^2+C+16*exteriorVarLambda C+6)*b^2) := by
  let a := exteriorVarLambda C
  have ha : 0≤a := zero_le_one.trans (exterior_var_lambda_domination hC).1
  have hC0 := zero_le_one.trans hC
  have hb2 : b≤b^2 := by nlinarith only [mul_nonneg (zero_le_one.trans hb) (sub_nonneg.mpr hb)]
  have hb21 := hb.trans hb2
  have h2 : Real.sqrt 2≤Real.exp 1 := by
    have h : (2:ℝ)≤Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    exact (Real.sqrt_le_sqrt (show (2:ℝ)≤2^2 by norm_num)).trans (by rw [Real.sqrt_sq (by norm_num : 0≤(2:ℝ))];exact h)
  unfold exteriorVart
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul hP' hc' hc (Real.exp_nonneg _)) h2 (Real.sqrt_nonneg _) (by positivity))
      (Real.exp_nonneg _)).trans ?_
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_sub]
  apply Real.exp_le_exp.mpr
  change 5*b+(C*(1+32*a)^2*b^2+C)+1 - -(16*a)*b ≤
    (C*(1+32*a)^2+C+16*a+6)*b^2
  have h₁ := mul_le_mul_of_nonneg_left hb21 (show 0≤C+1 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hb2 (show 0≤16*a+5 by positivity)
  nlinarith only [h₁,h₂]

end TFIMCKG
