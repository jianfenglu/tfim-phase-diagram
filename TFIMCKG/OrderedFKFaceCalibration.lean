module
public import TFIMCKG.OrderedFKRectFaceContinuum

/-! Exponential calibration of the three exposed-face error terms.
The proofs use the binomial generating function, not a loss by the
total number of subsets for the sparse-contact term. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedChoose_mul_pow_le (a j : ℕ) (hj : j ≤ a) (x : ℝ) (hx : 0 ≤ x) :
    (a.choose j:ℝ)*x^j ≤ (x+1)^a := by
  rw [add_pow]
  have hs := Finset.single_le_sum
    (f := fun i => x^i * (1:ℝ)^(a-i) * (a.choose i:ℝ))
    (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  simpa [mul_comm] using hs

/-- For a sufficiently small fixed density of contacts, binomial
selection plus paying all incident bridge costs still preserves an
exponential deficit. -/
theorem orderedFKFaceCalibration_sparse (B c : ℝ) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (a j : ℕ), j ≤ a → (j:ℝ) ≤ ρ*(a:ℝ) →
      (a.choose j:ℝ)*Real.exp (2*B*(j:ℝ))*Real.exp (-c*(a:ℝ)) ≤
        Real.exp (-(c/2)*(a:ℝ)) := by
  let x := min (c/4) (1/2)
  have hx : 0 < x := lt_min (by linarith) (by norm_num)
  have hx' : x < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hxc : x ≤ c/4 := min_le_left _ _
  let A := 2*B-Real.log x
  have hA : 0 < A := by
    dsimp [A]
    linarith [Real.log_neg hx hx']
  let ρ := c/(4*A)
  refine ⟨ρ, div_pos hc (by positivity),?_⟩
  intro a j hj hρ
  have hChoose := orderedChoose_mul_pow_le a j hj x hx.le
  have hBase : (x+1)^a ≤ Real.exp ((a:ℝ)*x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _
  have hAdjust : A*(j:ℝ) ≤ (c/4)*(a:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hρ hA.le
    have hEq : A*(ρ*(a:ℝ)) = (c/4)*(a:ℝ) := by
      dsimp [ρ]
      field_simp
    rwa [hEq] at hh
  have hExponent : (a:ℝ)*x+(A*(j:ℝ)-c*(a:ℝ)) ≤ -(c/2)*(a:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hxc (by positivity : 0 ≤ (a:ℝ))
    linarith only [h,hAdjust]
  calc
    _ = (a.choose j:ℝ)*x^j*Real.exp (A*(j:ℝ)-c*(a:ℝ)) := by
      rw [← Real.exp_log hx,← Real.exp_nat_mul]
      simp only [mul_assoc,← Real.exp_add]
      congr 2
      dsimp [A]
      ring
    _ ≤ Real.exp ((a:ℝ)*x)*Real.exp (A*(j:ℝ)-c*(a:ℝ)) :=
      mul_le_mul_of_nonneg_right (hChoose.trans hBase) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hExponent

/-- Choosing a sufficiently short physical time window makes a linear
number of defective columns exponentially unlikely. -/
theorem orderedFKFaceCalibration_temporal (θ c q : ℝ)
    (hθ : 0 < θ) (hq : 0 ≤ q) (hq' : q ≤ Real.exp (-(Real.log 2+c)/θ))
    (a r : ℕ) (hr : r ≤ a) (hr' : θ*(a:ℝ) ≤ (r:ℝ)) (hc : 0 ≤ c) :
    (a.choose r:ℝ)*q^r ≤ Real.exp (-c*(a:ℝ)) := by
  let L := (Real.log 2+c)/θ
  have hL : 0 ≤ L := div_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) hc) hθ.le
  have hChoose : (a.choose r:ℝ) ≤ Real.exp ((a:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : 0 < (2:ℝ))]
    simpa only [one_pow,mul_one,show (1:ℝ)+1 = 2 by norm_num]
      using orderedChoose_mul_pow_le a r hr 1 zero_le_one
  have hLoss : L*(θ*(a:ℝ)) ≤ L*(r:ℝ) := mul_le_mul_of_nonneg_left hr' hL
  have he : L*(θ*(a:ℝ)) = (Real.log 2+c)*(a:ℝ) := by
    dsimp [L]
    field_simp
  rw [he] at hLoss
  have hqPow : q^r ≤ Real.exp (-(r:ℝ)*L) := by
    rw [show -(r:ℝ)*L = (r:ℝ)*(-L) by ring,Real.exp_nat_mul]
    have hExp : -(Real.log 2+c)/θ = -L := by dsimp [L]; ring
    exact pow_le_pow_left₀ hq (by rwa [hExp] at hq') _
  calc
    _ ≤ Real.exp ((a:ℝ)*Real.log 2)*Real.exp (-(r:ℝ)*L) :=
      mul_le_mul hChoose hqPow (pow_nonneg hq _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [hLoss]

/-- Repeated fresh completion events at the uniform corridor rate. -/
theorem orderedFKFaceCalibration_corridor (p θ : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (a m : ℕ) (hm : θ*(a:ℝ) ≤ (m:ℝ)) :
    (1-p)^m ≤ Real.exp (-(p*θ)*(a:ℝ)) := by
  have he : 1-p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
  calc
    _ ≤ Real.exp (-p)^m := pow_le_pow_left₀ (sub_nonneg.mpr hp') he _
    _ = Real.exp ((m:ℝ)*(-p)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hm hp
      nlinarith only [h]

end TFIMCKG
