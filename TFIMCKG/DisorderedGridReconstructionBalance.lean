module
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Exp
/-! Scalar part of Supplement Lemma 2.3. The adaptive coarse grid
has M = ⌈exp(L/(2ξ₀))⌉ and the final range is exactly 3ξ₀.
The constants are independent of the fine mesh and ambient volume. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem disordered_exp_div_sub_le (a M : ℝ) (hM : 1≤M) :
    Real.exp (a/M)-1 ≤ (Real.exp a-1)/M := by
  have hm : 0<M := by linarith
  have ht1 : 0≤1/M := by positivity
  have ht2 : 0≤1-1/M := sub_nonneg.mpr ((div_le_one hm).mpr hM)
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ a) ht2 ht1
    (show (1-1/M)+1/M=1 by ring)
  simp only [smul_eq_mul, mul_zero,zero_add,Real.exp_zero,mul_one] at h
  rw [show 1/M*a=a/M by ring] at h
  rw [sub_div]
  simp only [div_eq_mul_inv,one_mul] at h ⊢
  rw [mul_comm M⁻¹ (Real.exp a)] at h
  linarith

def disorderedGridChoice (L ξ : ℝ) : ℕ := ⌈Real.exp (L/(2*ξ))⌉₊

theorem disorderedGridChoice_ge (L ξ : ℝ) :
    Real.exp (L/(2*ξ))≤(disorderedGridChoice L ξ:ℝ) := Nat.le_ceil _

theorem disorderedGridChoice_le (L ξ : ℝ) (hξ : 0<ξ) (hL : 0≤L) :
    (disorderedGridChoice L ξ:ℝ)≤2*Real.exp (L/(2*ξ)) := by
  apply (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans
  have he : 1≤Real.exp (L/(2*ξ)) := Real.one_le_exp_iff.mpr (by positivity)
  linarith

theorem disorderedGridChoice_balance (L ξ c C : ℝ)
    (hξ : 0<ξ) (hL : 0≤L) (hc : 0≤c) (hC : 0≤C) :
    c*(disorderedGridChoice L ξ:ℝ)*(1+L)*Real.exp (-L/ξ) +
        C/(disorderedGridChoice L ξ:ℝ) ≤
      (2*c*(1+6*ξ)+C)*Real.exp (-L/(3*ξ)) := by
  let M : ℝ := disorderedGridChoice L ξ
  let x := L/(6*ξ)
  have hx : 0≤x := by dsimp [x]; positivity
  have hM0 : 0<M := (Real.exp_pos _).trans_le (disorderedGridChoice_ge L ξ)
  have hMlow : Real.exp (3*x)≤M := by
    rw [show 3*x=L/(2*ξ) by dsimp [x]; ring]
    exact disorderedGridChoice_ge L ξ
  have hMtop : M≤2*Real.exp (3*x) := by
    rw [show 3*x=L/(2*ξ) by dsimp [x]; ring]
    exact disorderedGridChoice_le L ξ hξ hL
  have hLid : L = 6*ξ*x := by dsimp [x]; field_simp
  have hxi : -L/ξ = -6*x := by dsimp [x]; ring
  have hxi3 : -L/(3*ξ) = -2*x := by dsimp [x]; ring
  have hLin : 1+L ≤ (1+6*ξ)*Real.exp x := by
    have h1 := Real.one_le_exp_iff.mpr hx
    have h2 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc
      _ = 1+6*ξ*x := by nth_rw 1 [hLid]
      _ ≤ Real.exp x+6*ξ*Real.exp x := by gcongr
      _ = _ := by ring
  have h3 : Real.exp (-3*x) ≤ Real.exp (-2*x) := Real.exp_le_exp.mpr (by linarith)
  change c*M*(1+L)*Real.exp (-L/ξ)+C/M≤_
  rw [hxi,hxi3]
  have hA : c*M*(1+L)*Real.exp (-6*x) ≤ (2*c*(1+6*ξ))*Real.exp (-2*x) := by
    calc
      _ ≤ c*(2*Real.exp (3*x))*((1+6*ξ)*Real.exp x)*Real.exp (-6*x) := by gcongr
      _ = (2*c*(1+6*ξ))*(Real.exp (3*x)*Real.exp x*Real.exp (-6*x)) := by ring
      _ = _ := by rw [←Real.exp_add,←Real.exp_add]; congr 2; ring
  have hB : C/M≤C*Real.exp (-2*x) := by
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hC
    apply le_trans ((inv_le_inv₀ hM0 (Real.exp_pos _)).mpr hMlow)
    rw [←Real.exp_neg]
    simpa only [neg_mul] using h3
  linarith

end TFIMCKG
