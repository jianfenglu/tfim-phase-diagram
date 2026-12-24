module
public import TFIMCKG.ExteriorLRKernel
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Quarter-root Lieb–Robinson weight and finite convolution bound.
The underlying polynomial mass is a hypothesis here, not a TFIM
lattice counting theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators

def exteriorLRPoly (r : ℝ) : ℝ := 1/(1+r)^4

def exteriorLRWeight (a r : ℝ) : ℝ :=
  Real.exp (-a*Real.sqrt (Real.sqrt r))*exteriorLRPoly r

theorem exterior_lr_poly_nonneg (r : ℝ) (hr : 0≤r) : 0≤exteriorLRPoly r := by
  unfold exteriorLRPoly
  positivity

theorem exterior_lr_weight_nonneg (a r : ℝ) (hr : 0≤r) : 0≤exteriorLRWeight a r :=
  mul_nonneg (Real.exp_pos _).le (exterior_lr_poly_nonneg r hr)

private theorem exterior_lr_sqrt_subadd (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    Real.sqrt (x+y)≤Real.sqrt x+Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  exact ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    by nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,
      mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]⟩

theorem exterior_lr_quarter_root_triangle (r x y : ℝ) (hx : 0≤x) (hy : 0≤y)
    (hr : r≤x+y) :
    Real.sqrt (Real.sqrt r)≤Real.sqrt (Real.sqrt x)+Real.sqrt (Real.sqrt y) :=
  (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hr)).trans
    ((Real.sqrt_le_sqrt (exterior_lr_sqrt_subadd x y hx hy)).trans
      (exterior_lr_sqrt_subadd _ _ (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)))

private theorem exterior_lr_poly_at_half (x r : ℝ) (hx : 0≤x) (hr : 0≤r) (h : r≤2*x) :
    exteriorLRPoly x≤16*exteriorLRPoly r := by
  unfold exteriorLRPoly
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hb : 1+r≤2*(1+x) := by linarith only [h]
  have hp := pow_le_pow_left₀ (show 0≤1+r by positivity) hb 4
  simpa only [one_mul,mul_pow,show (2:ℝ)^4=16 by norm_num] using hp

theorem exterior_lr_weight_product_bound (a r x y : ℝ) (ha : 0≤a)
    (hr : 0≤r) (hx : 0≤x) (hy : 0≤y) (htri : r≤x+y) :
    exteriorLRWeight a x*exteriorLRWeight a y≤
      16*exteriorLRWeight a r*(exteriorLRPoly x+exteriorLRPoly y) := by
  let q (u : ℝ) := Real.sqrt (Real.sqrt u)
  let E (u : ℝ) := Real.exp (-a*q u)
  have he : E x*E y≤E r := by
    unfold E
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hq : q r≤q x+q y := exterior_lr_quarter_root_triangle r x y hx hy htri
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hq)]
  have hPoly : exteriorLRPoly x*exteriorLRPoly y≤
      (16*exteriorLRPoly r)*(exteriorLRPoly x+exteriorLRPoly y) := by
    have xp := exterior_lr_poly_nonneg x hx
    have yp := exterior_lr_poly_nonneg y hy
    have rp := exterior_lr_poly_nonneg r hr
    by_cases h : r≤2*x
    · exact (mul_le_mul_of_nonneg_right (exterior_lr_poly_at_half x r hx hr h) yp).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left xp) (by positivity))
    · have h' : r≤2*y := by linarith only [htri,lt_of_not_ge h]
      rw [mul_comm (exteriorLRPoly x)]
      exact (mul_le_mul_of_nonneg_right (exterior_lr_poly_at_half y r hy hr h') xp).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right yp) (by positivity))
  change (E x*exteriorLRPoly x)*(E y*exteriorLRPoly y)≤
    16*(E r*exteriorLRPoly r)*(exteriorLRPoly x+exteriorLRPoly y)
  calc
    _ = (E x*E y)*(exteriorLRPoly x*exteriorLRPoly y) := by ring
    _ ≤ E r*((16*exteriorLRPoly r)*(exteriorLRPoly x+exteriorLRPoly y)) :=
      mul_le_mul he hPoly (mul_nonneg (exterior_lr_poly_nonneg x hx)
        (exterior_lr_poly_nonneg y hy)) (Real.exp_pos _).le
    _ = _ := by ring

theorem exterior_lr_weight_convolution {ι : Type*} [Fintype ι]
    (d : ι→ι→ℝ) (a P : ℝ) (ha : 0≤a)
    (hpos : ∀x y,0≤d x y) (hsymm : ∀x y,d x y=d y x)
    (htri : ∀x y z,d x y≤d x z+d z y)
    (hP : ∀u,(∑ v,exteriorLRPoly (d u v))≤P) (u v : ι) :
    (∑ z,exteriorLRWeight a (d u z)*exteriorLRWeight a (d z v))≤
      (32*P)*exteriorLRWeight a (d u v) := by
  let A := exteriorLRWeight a (d u v)
  have hA : 0≤A := exterior_lr_weight_nonneg _ _ (hpos u v)
  have hLeft := hP u
  have hRight : (∑ z,exteriorLRPoly (d z v))≤P := by
    exact (Finset.sum_congr rfl (fun z _=>congrArg exteriorLRPoly (hsymm z v))).le.trans (hP v)
  calc
    _ ≤ ∑ z,16*A*(exteriorLRPoly (d u z)+exteriorLRPoly (d z v)) :=
      Finset.sum_le_sum (fun z _=>exterior_lr_weight_product_bound a _ _ _ ha
        (hpos u v) (hpos u z) (hpos z v) (htri u v z))
    _ = (16*A)*((∑ z,exteriorLRPoly (d u z))+(∑ z,exteriorLRPoly (d z v))) := by
      rw [←Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (16*A)*(P+P) :=
      mul_le_mul_of_nonneg_left (add_le_add hLeft hRight) (by positivity)
    _ = _ := by change (16*A)*(P+P)=(32*P)*A; ring

end TFIMCKG
