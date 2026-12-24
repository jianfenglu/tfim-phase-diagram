module
public import TFIMCKG.ModularTanhScreen
public import TFIMCKG.TransportGibbsDerivative

/-! The regular multiplier for the exact Gibbs-amplitude source. Unlike a
quotient by a commutator, this formula includes coincident energy levels. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Interval BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n]

def gibbsSourceScalar (w : ℝ) : ℝ :=
  if w = 0 then 1 else Real.tanh (w/4)/(w/4)

theorem gibbsSourceScalar_integral (w : ℝ) :
    (∫ s : ℝ in (0:ℝ)..1, (Real.cosh (s*w/4))^(-2 : ℤ)) = gibbsSourceScalar w := by
  by_cases hw : w = 0
  · simp [hw, gibbsSourceScalar]
  let a : ℝ := w/4
  have ha : a ≠ 0 := div_ne_zero hw (by norm_num)
  have hd (s : ℝ) :
      HasDerivAt (fun t : ℝ => Real.tanh (a*t)) (a / (Real.cosh (a*s))^2) s := by
    have h := ((Real.hasDerivAt_sinh (a*s)).div (Real.hasDerivAt_cosh (a*s))
      (Real.cosh_pos _).ne').comp s ((hasDerivAt_id s).const_mul a)
    have hh : HasDerivAt (fun t : ℝ => Real.tanh (a*t)) ((Real.cosh (a*s)^2)⁻¹*a) s := by
      simpa only [Real.tanh_eq_sinh_div_cosh, Function.comp_def,id_eq,mul_one,Pi.div_apply,
        ← sq,Real.cosh_sq_sub_sinh_sq,one_div,div_mul_eq_mul_div,one_mul] using h
    convert hh using 1
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => Real.tanh (a*t)) (a := (0:ℝ)) (b := 1)
    (fun s _ => hd s) (by
      exact (continuous_const.div ((Real.continuous_cosh.comp (by fun_prop)).pow 2)
        (fun s => pow_ne_zero _ (Real.cosh_pos _).ne')).intervalIntegrable _ _)
  have he (s : ℝ) : a / (Real.cosh (a*s))^2 = a * (Real.cosh (s*w/4))^(-2 : ℤ) := by
    rw [show a*s = s*w/4 by dsimp [a]; ring, zpow_neg]
    simp [div_eq_mul_inv]
  simp_rw [he] at hh
  rw [intervalIntegral.integral_const_mul] at hh
  simp only [mul_one,mul_zero,Real.tanh_zero,sub_zero] at hh
  rw [gibbsSourceScalar,ite_eq_right hw,← show a=w/4 from rfl,eq_div_iff ha]
  linarith

theorem gibbsSourceScalar_dividedDifference (x y : ℝ) :
    (∫ s : ℝ in (0:ℝ)..1, Real.exp (-(s*x+(1-s)*y)/2)) =
    ((Real.exp (-x/2) + Real.exp (-y/2))/2) * gibbsSourceScalar (x-y) := by
  by_cases he : x = y
  · subst x
    have h (s : ℝ) : -(s*y+(1-s)*y)/2 = -y/2 := by ring
    simp_rw [h]
    simp [gibbsSourceScalar,intervalIntegral.integral_const]
  have hdxy : x-y ≠ 0 := sub_ne_zero.mpr he
  let a := (x-y)/4
  let b := -(x+y)/4
  have ha : a ≠ 0 := div_ne_zero hdxy (by norm_num)
  let F (s : ℝ) := Real.exp (-(s*x+(1-s)*y)/2)
  have hder (s : ℝ) : HasDerivAt F ((-2*a)*F s) s := by
    have hb : HasDerivAt (fun t : ℝ => -(t*x+(1-t)*y)/2) (-2*a) s := by
      convert ((((hasDerivAt_id s).mul_const x).add
        (((hasDerivAt_const s 1).sub (hasDerivAt_id s)).mul_const y)).neg.div_const 2) using 1 <;>
        simp [a]; ring
    simpa [F,mul_comm] using hb.exp
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (a := (0:ℝ)) (b := 1) (fun s _ => hder s)
    ((by fun_prop : Continuous (fun s => (-2*a)*F s)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hh
  have h1 : F 1 = Real.exp b * Real.exp (-a) := by
    rw [← Real.exp_add]; dsimp [F,a,b]; congr 1; ring
  have h0 : F 0 = Real.exp b * Real.exp a := by
    rw [← Real.exp_add]; dsimp [F,a,b]; congr 1; ring
  have hx : Real.exp (-x/2) = F 1 := by simp [F]
  have hy : Real.exp (-y/2) = F 0 := by simp [F]
  change (∫ s in (0:ℝ)..1,F s) = _
  rw [hx,hy, h1,h0,gibbsSourceScalar,ite_eq_right hdxy,← show a=(x-y)/4 from rfl]
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq]
  have hn : Real.exp a + Real.exp (-a) ≠ 0 :=
    ne_of_gt (add_pos (Real.exp_pos _) (Real.exp_pos _))
  apply (mul_left_cancel₀ (show -2*a ≠ 0 by exact mul_ne_zero (by norm_num) ha))
  rw [hh,h1,h0]
  field_simp [ha,hn]
  ring

def gibbsSourceScreen (Q V : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ s : ℝ in (0:ℝ)..1, modularSechScreen Q (modularSechScreen Q V s) s

theorem gibbsSourceScreen_eq_bohr {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (V : Matrix n n ℂ) :
    gibbsSourceScreen Q V = bohrMultiplier hQ (fun w => (gibbsSourceScalar w : ℂ)) V := by
  let w (i j : n) := hQ.eigenvalues i - hQ.eigenvalues j
  let e (i j : n) := bohrEntry hQ V i j
  let f (v s : ℝ) : ℂ := ((Real.cosh (s*v/4))^(-2 : ℤ) : ℝ)
  have hf (v : ℝ) : Continuous (f v) := by
    refine Complex.continuous_ofReal.comp ?_
    exact (Real.continuous_cosh.comp (by fun_prop)).zpow₀ _ (fun s => Or.inl (Real.cosh_pos _).ne')
  have heq (s : ℝ) : modularSechScreen Q (modularSechScreen Q V s) s =
      ∑ i, ∑ j, f (w i j) s • e i j := by
    rw [modularSechScreen_eq_bohr hQ,modularSechScreen_eq_bohr hQ,
      bohrMultiplier_comp,bohrMultiplier_eq_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    congr 1
    simp [w,f,zpow_neg,pow_two]
  unfold gibbsSourceScreen
  simp_rw [heq]
  rw [bohrMultiplier_eq_sum,intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl; intro i _
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl; intro j _
      rw [intervalIntegral.integral_smul_const]
      congr 1
      change (∫ s : ℝ in (0:ℝ)..1, ((Real.cosh (s*w i j/4))^(-2 : ℤ) : ℝ) : ℂ) = _
      rw [intervalIntegral.integral_ofReal,gibbsSourceScalar_integral]
    · intro j _; exact ((hf _).smul continuous_const).intervalIntegrable _ _
  · intro i _; exact (continuous_finsetSum _ (fun j _ => (hf _).smul continuous_const)).intervalIntegrable _ _

theorem gibbsSourceScreen_norm_le {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (V : Matrix n n ℂ) : ‖gibbsSourceScreen Q V‖ ≤ ‖V‖ := by
  unfold gibbsSourceScreen
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (1:ℝ))
    (fun s _ => (modularSechScreen_contract hQ (modularSechScreen Q V s) s).trans
      (modularSechScreen_contract hQ _ _))

end TFIMCKG
