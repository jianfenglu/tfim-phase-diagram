module
public import TFIMCKG.RegionalEntropyBudget

/-! Summability of the exact source-radius envelope, with the quartic
clock and fifth-power recursion of the two-dimensional manuscript. -/
@[expose] public noncomputable section
namespace TFIMCKG

private theorem rsSum (p : ℕ) (a : ℝ) (ha : 0<a) :
    Summable (fun n : ℕ=>(1+(n:ℝ))^p*Real.exp (-a*(n:ℝ))) := by
  let f (n : ℕ) := (n:ℝ)^p*Real.exp (-a*(n:ℝ))
  have h : Summable f := Real.summable_pow_mul_exp_neg_nat_mul _ ha
  apply (((summable_nat_add_iff 1).mpr h).mul_left (Real.exp a)).congr
  intro n
  dsimp only [f]; push_cast
  rw [add_comm (n:ℝ) 1,← mul_left_comm,← Real.exp_add]
  congr 2; ring

/-- The radius required both by the undressed residual localization and
the two H,C clock bounds. -/
def regionalCombinedCore (θ η clock : ℝ) (r₀ j : ℕ) : ℕ :=
  max (regionalResidualCore θ clock r₀ j)
    (regionalClockRadius η clock (regionalExpansionScale r₀ j))

theorem regionalCombinedCore_growth (θ η clock : ℝ) (hθ : 0<θ) (hη : 0<η) :
    ∃ B : ℝ, 0≤B ∧ ∀(r₀ j : ℕ),
      1+(regionalCombinedCore θ η clock r₀ j:ℝ)≤B*(1+(regionalExpansionScale r₀ j:ℝ))^4 := by
  let C (u : ℝ) := 2+(|clock|+4)/u
  have hc {u : ℝ} (hu : 0<u) : 0≤C u := by dsimp only [C]; positivity
  refine ⟨6+4*C θ+C η,by have h1:=hc hθ; have h2:=hc hη; positivity,?_⟩
  intro r₀ j
  let r := regionalExpansionScale r₀ j
  let T : ℝ := (1+(r:ℝ))^4
  have hT : 1≤T := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) r])
  have hT₀ := zero_le_one.trans hT
  have h1 : (regionalClockRadius θ clock r:ℝ)≤C θ*T := (regionalClockRadius_controls _ _ hθ r).2.1
  have h2 : (regionalClockRadius η clock r:ℝ)≤C η*T := (regionalClockRadius_controls _ _ hη r).2.1
  change (1:ℝ)+((max (4*(regionalClockRadius θ clock r+1)+1) (regionalClockRadius η clock r):ℕ):ℝ) ≤ _
  push_cast
  rw [add_max]
  apply max_le
  · change _ ≤ (6+4*C θ+C η)*T
    nlinarith only [h1,hT,mul_nonneg (hc hη) hT₀]
  · change _ ≤ (6+4*C θ+C η)*T
    nlinarith only [h2,hT,mul_nonneg (hc hθ) hT₀]

/-- All fixed polynomial powers of the real physical core and the linear
factor from product stripping are summable against preceding-radius decay.
This is the last scale summation in (7.2), without a volume truncation. -/
theorem regionalEntropyScales_summable (θ η clock a : ℝ) (hθ : 0<θ) (hη : 0<η) (ha : 0<a)
    (r₀ : ℕ) (hr : 2≤r₀) (p : ℕ) :
    Summable fun j : ℕ => (1+(regionalCombinedCore θ η clock r₀ (j+1):ℝ))^p *
      (1+(j:ℝ))*Real.exp (-a*(regionalExpansionScale r₀ j:ℝ)) := by
  obtain ⟨B,hB,h⟩ := regionalCombinedCore_growth θ η clock hθ hη
  let R := regionalExpansionScale r₀
  let m := 20*p+1
  have hi := ((rsSum m a ha).comp_injective (regionalExpansionScale_strictMono r₀ hr).injective).mul_left ((16*B)^p)
  refine hi.of_nonneg_of_le (fun j=>by positivity) ?_
  intro j
  let t : ℝ := 1+(R j:ℝ)
  have ht : 1≤t := by dsimp only [t]; linarith [Nat.cast_nonneg (α:=ℝ) (R j)]
  have ht₀ := zero_le_one.trans ht
  have hR : (R (j+1):ℝ)=(R j:ℝ)^5 := by exact_mod_cast (show R (j+1)=(R j)^5 from rfl)
  have h₃ : 1+(R (j+1):ℝ)≤2*t^5 := by
    rw [hR]
    have h4 : (R j:ℝ)≤t := by dsimp only [t]; linarith
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) h4 5,one_le_pow₀ ht (n:=5)]
  have hC : 1+(regionalCombinedCore θ η clock r₀ (j+1):ℝ)≤(16*B)*t^20 := by
    calc
      _ ≤ B*(1+(R (j+1):ℝ))^4 := h _ _
      _ ≤ B*(2*t^5)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₃ 4) hB
      _ = _ := by ring
  have hJ : 1+(j:ℝ)≤t := by
    have hn : j≤R j := by have h := regionalExpansionScale_lower r₀ hr j; dsimp [R]; omega
    dsimp only [t]; exact_mod_cast Nat.add_le_add_left hn 1
  calc
    _ ≤ ((16*B)*t^20)^p*t*Real.exp (-a*(R j:ℝ)) := by gcongr
    _ = _ := by
      change _=(16*B)^p*(t^m*Real.exp (-a*(R j:ℝ)))
      dsimp only [m]; rw [mul_pow,←pow_mul,pow_succ]; ring

end TFIMCKG
