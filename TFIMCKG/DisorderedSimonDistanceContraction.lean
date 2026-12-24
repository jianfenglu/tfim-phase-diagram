module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Abstract weighted distance iteration. A fixed positive-mass
kernel with total ≤1/2 and bounded displacement yields exponential
decay; the outer system need not be transitive. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

theorem disordered_weighted_shell_geometric
    {X E : Type*} [Fintype E] (D : X→X→ℕ) (s : ℕ) (_hs : 0<s)
    (F : X→X→ℝ) (W : X→E→ℝ) (Z : X→E→X)
    (hF : ∀x y,F x y≤1) (hW : ∀x e,0≤W x e) (hMass : ∀x,∑ e,W x e≤1/2)
    (hStep : ∀x y,s≤D x y →
      F x y≤∑ e,W x e*F (Z x e) y)
    (hD : ∀x y e,D x y≤s+D (Z x e) y) :
    ∀ n : ℕ,∀x y,n*s≤D x y→F x y≤(1/2:ℝ)^n := by
  intro n
  induction n with
  | zero => intro x y _; simpa only [pow_zero] using hF x y
  | succ n ih =>
    intro x y hxy
    have hS : s≤D x y := by
      rw [Nat.succ_mul] at hxy
      omega
    calc
      _ ≤ ∑ e,W x e*F (Z x e) y := hStep x y hS
      _ ≤ ∑ e,W x e*(1/2:ℝ)^n := by
        apply Finset.sum_le_sum
        intro e _
        apply mul_le_mul_of_nonneg_left _ (hW x e)
        apply ih
        have hh := hD x y e
        rw [Nat.succ_mul] at hxy
        omega
      _ = (∑ e,W x e)*(1/2:ℝ)^n := (Finset.sum_mul ..).symm
      _ ≤ (1/2:ℝ)*(1/2:ℝ)^n :=
        mul_le_mul_of_nonneg_right (hMass x) (by positivity)
      _ = _ := by rw [pow_succ,mul_comm]

/-- Pay one block-rounding factor of two, retaining the induced length
s/log 2 in the physical lattice metric units. -/
theorem disordered_half_pow_blocks_exp (s d : ℕ) (hs : 0<s) :
    (1/2:ℝ)^(d/s)≤2*Real.exp (-(d:ℝ)/((s:ℝ)/Real.log 2)) := by
  have hl : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hsc : 0<(s:ℝ) := by exact_mod_cast hs
  have hmod : d%s<s := Nat.mod_lt _ hs
  have hsplit : d%s+s*(d/s)=d := Nat.mod_add_div d s
  have hsplit' : ((d%s:ℕ):ℝ)+(s:ℝ)*((d/s:ℕ):ℝ)=(d:ℝ) := by exact_mod_cast hsplit
  have hmod' : ((d%s:ℕ):ℝ)<(s:ℝ) := by exact_mod_cast hmod
  have hf : (d:ℝ)/(s:ℝ)≤(d/s:ℕ)+1 := by
    apply (div_le_iff₀ hsc).mpr
    rw [add_mul,one_mul,mul_comm ((d/s:ℕ):ℝ) (s:ℝ)]
    linarith only [hsplit',hmod']
  have hExp : (1/2:ℝ)=Real.exp (-Real.log 2) := by
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]
  calc
    _ = Real.exp (-Real.log 2*((d/s:ℕ):ℝ)) := by
      rw [hExp,←Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ Real.exp (Real.log 2-(d:ℝ)/((s:ℝ)/Real.log 2)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hf hl.le
      have hh : (d:ℝ)/((s:ℝ)/Real.log 2)=((d:ℝ)/(s:ℝ))*Real.log 2 := by
        rw [div_div_eq_mul_div,div_mul_eq_mul_div]
      rw [hh]
      nlinarith only [h]
    _ = _ := by rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2),div_eq_mul_inv,←Real.exp_neg,←neg_div]

end TFIMCKG
