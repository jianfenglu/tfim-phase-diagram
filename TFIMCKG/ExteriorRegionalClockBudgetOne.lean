module
public import TFIMCKG.RegionalStaticClock

/-! Constant-one time-window budget. -/
@[expose] public noncomputable section
namespace TFIMCKG
private theorem rsPowOne (R : ℝ) (hR : 0≤R) :
    (1+R)^8≤Real.exp (8*R) := calc
  _ ≤ (Real.exp R)^8 := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp R]) _
  _ = _ := by rw [←Real.exp_nat_mul];norm_num

theorem regional_static_clock_one (R m c clock P S E : ℝ) (hR : 1≤R) (hm : 0≤m) (hc : 0≤c)
    (hP : 0≤P) (hS : 0≤S) (hsize : m≤4*(1+R)^2)
    (hclock : 50*c+20≤clock) :
    let T := Real.exp (clock*(1+R)^4)
    let θ := Real.exp (-(10*R))
    let a := (1-θ)*T
    0<a ∧ a<T ∧ (S*(1+R)^8/a)*(T-a)≤2*S*Real.exp (-R) ∧
    ((T-a)*(E)≤P*(1+R)^8 →
      Real.exp (-R)+Real.exp (c*(1+m+R)^2)*Real.sqrt E ≤
      (1+Real.sqrt (P))*Real.exp (-R)) := by
  intro T θ a
  have hT : 0<T := Real.exp_pos _
  have hθ : 0<θ := Real.exp_pos _
  have hθ₂ : θ≤1/2 := by
    rw [show θ=(Real.exp (10*R))⁻¹ from Real.exp_neg _,one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (10*R)])
  have ha : 0<a := mul_pos (by linarith) hT
  have had : T-a=θ*T := by dsimp only [a];ring
  have haT : a<T := sub_pos.mp (had ▸ mul_pos hθ hT)
  refine ⟨ha,haT,?_,?_⟩
  · rw [had]
    have hg : (S*(1+R)^8/a)*(θ*T)≤2*S*(1+R)^8*θ := by
      rw [div_mul_eq_mul_div,div_le_iff₀ ha]
      dsimp only [a]
      have hh := mul_le_mul_of_nonneg_right hθ₂ (by positivity : 0≤2*S*(1+R)^8*θ*T)
      linarith only [hh]
    apply hg.trans
    calc 2*S*(1+R)^8*θ ≤ 2*S*Real.exp (8*R)*θ := by gcongr;exact rsPowOne R (by linarith)
         _ = 2*S*Real.exp (-(2*R)) := by rw [mul_assoc,←Real.exp_add];congr 2;ring
         _ ≤ 2*S*Real.exp (-R) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · intro he
    rw [had] at he
    have h8 := rsPowOne R (by linarith)
    have hden : 0<θ*T := by positivity
    have hEE : E≤(P)*Real.exp (18*R-clock*(1+R)^4) := by
      apply (le_of_mul_le_mul_left (a:=θ*T) _ hden)
      calc _ = (θ*T)*(E) := by ring
           _ ≤ P*Real.exp (8*R) := he.trans (mul_le_mul_of_nonneg_left h8 hP)
           _ = _ := by
            have hex : θ*T*Real.exp (18*R-clock*(1+R)^4)=Real.exp (8*R) := by
              dsimp only [T,θ];rw [←Real.exp_add,←Real.exp_add];congr 1;ring
            rw [←hex];ring
    have hbase : 1+R≤(1+R)^2 := le_self_pow₀ (by linarith) (by decide)
    have hv : (1+m+R)^2≤25*(1+R)^4 := by
      have hsq := pow_le_pow_left₀ (by linarith : 0≤1+m+R)
        (by linarith : 1+m+R≤5*(1+R)^2) 2
      nlinarith only [hsq]
    have hR₄ : R≤(1+R)^4 := (by linarith : R≤1+R).trans (le_self_pow₀ (by linarith) (by decide))
    have hcomp : c*(1+m+R)^2+(18*R-clock*(1+R)^4)/2≤-R := by
      nlinarith only [mul_le_mul_of_nonneg_left hv hc,mul_le_mul_of_nonneg_right hclock (by positivity : 0≤(1+R)^4),hR₄]
    have hf : Real.exp (c*(1+m+R)^2)*Real.sqrt E ≤ Real.sqrt (P)*Real.exp (-R) := calc
      _ ≤ Real.exp (c*(1+m+R)^2)*Real.sqrt ((P)*Real.exp (18*R-clock*(1+R)^4)) := by gcongr
      _ = Real.sqrt (P)*Real.exp (c*(1+m+R)^2+(18*R-clock*(1+R)^4)/2) := by
        rw [Real.sqrt_mul hP,←Real.exp_half,Real.exp_add];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcomp) (Real.sqrt_nonneg _)
    linarith only [hf]

end TFIMCKG
