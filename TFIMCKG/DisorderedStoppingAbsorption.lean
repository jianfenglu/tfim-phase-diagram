module
public import TFIMCKG.DisorderedResamplingGate

/-! Explicit finite-size exponential absorption at the end of Proposition 2.4.
This scalar bound does not assume or construct the stopped worldline identity. -/
@[expose] public noncomputable section
namespace TFIMCKG

/-- The variation on the small last generation is absorbed by its survival
probability. The variation on the full collar is absorbed by the large-total-
population estimate. Constants here are valid at every generation, including zero. -/
theorem disorderedStopping_absorption
    (n : ℕ) (q a d c k B : ℝ)
    (hq : 0 < q) (ha : 0 < a) (hqa : Real.log q ≤ -4*a)
    (hd : 0 < d) (hc : 0 ≤ c) (hk : 0 ≤ k) (hB : 0 ≤ B) :
    k*q^(n/2)*(1+Real.exp (a*(n:ℝ))) +
      B*Real.exp (-d*(n:ℝ)*((n/2:ℕ):ℝ))*(1+Real.exp (c*(n:ℝ))) ≤
    (2*k*Real.exp (4*a) + 2*B*Real.exp ((c+d+a)^2/(2*d))) *
      Real.exp (-a*(n:ℝ)) := by
  let x : ℝ := n
  let m : ℝ := (n/2:ℕ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hfN : n ≤ 2 * (n/2) + 2 := by omega
  have hf : x ≤ 2*m+2 := by
    change (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+2
    exact_mod_cast hfN
  have hsplit (u : ℝ) (hu : 0 ≤ u) :
      1+Real.exp (u*x) ≤ 2*Real.exp (u*x) := by
    have he := Real.one_le_exp (mul_nonneg hu hx)
    linarith
  have hsmall : k*q^(n/2)*(1+Real.exp (a*x)) ≤
      (2*k*Real.exp (4*a))*Real.exp (-a*x) := by
    calc
      _ ≤ k*q^(n/2)*(2*Real.exp (a*x)) :=
        mul_le_mul_of_nonneg_left (hsplit a ha.le) (mul_nonneg hk (pow_nonneg hq.le _))
      _ = (2*k)*Real.exp (m*Real.log q+a*x) := by
        rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hq]
        ring
      _ ≤ (2*k)*Real.exp (4*a-a*x) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hs := mul_le_mul_of_nonneg_left hqa hm
        have ht := mul_le_mul_of_nonneg_left hf (show 0≤2*a by positivity)
        linarith only [hs,ht]
      _ = _ := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        ring
  have hlarge : B*Real.exp (-d*x*m)*(1+Real.exp (c*x)) ≤
      (2*B*Real.exp ((c+d+a)^2/(2*d))) * Real.exp (-a*x) := by
    have hfm : x/2-1 ≤ m := by linarith only [hf]
    have hdm := mul_le_mul_of_nonneg_left hfm (mul_nonneg hd.le hx)
    have hsq : (c+d+a)*x-d*x^2/2 ≤ (c+d+a)^2/(2*d) := by
      apply (le_div_iff₀ (show 0<2*d by positivity)).mpr
      nlinarith only [sq_nonneg (d*x-(c+d+a))]
    calc
      _ ≤ B*Real.exp (-d*x*m)*(2*Real.exp (c*x)) :=
        mul_le_mul_of_nonneg_left (hsplit c hc) (by positivity)
      _ = (2*B)*Real.exp (-d*x*m+c*x) := by rw [Real.exp_add]; ring
      _ ≤ (2*B)*Real.exp ((c+d+a)^2/(2*d)-a*x) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith only [hdm,hsq]
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
  exact (add_le_add hsmall hlarge).trans_eq (by ring)

/-- Choose the stopping threshold from q and the single-site variation cost,
then convert generation decay to distance decay with the exact floor. -/
theorem disorderedStopping_spatial_absorption
    (s : ℕ) (hs : 0 < s) (q t v c k B : ℝ)
    (hq : 0 < q) (hq1 : q < 1) (ht : 1 < t) (hv : 0 ≤ v)
    (hc : 0 ≤ c) (hk : 0 ≤ k) (hB : 0 ≤ B) :
    ∃ ε a C : ℝ, 0 < ε ∧ 0 < a ∧ 0 ≤ C ∧
      ∀ r : ℕ,
        let n := r / s
        k*q^(n/2)*(1+Real.exp (v*ε*(n:ℝ))) +
          B*Real.exp (-(ε*Real.log t)*(n:ℝ)*((n/2:ℕ):ℝ))*(1+Real.exp (c*(r:ℝ))) ≤
            C*Real.exp (-a*(r:ℝ)) := by
  let a := -Real.log q/4
  let ε := a/(1+v)
  let d := ε*Real.log t
  let u := c*(s:ℝ)
  let M := 2*k*Real.exp (4*a) + 2*(B*Real.exp u)*Real.exp ((u+d+a)^2/(2*d))
  have ha : 0 < a := by dsimp [a]; linarith only [Real.log_neg hq hq1]
  have hε : 0 < ε := div_pos ha (by linarith)
  have hd : 0 < d := mul_pos hε (Real.log_pos ht)
  have hu : 0 ≤ u := mul_nonneg hc (Nat.cast_nonneg _)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  refine ⟨ε,a/(s:ℝ),M*Real.exp a,hε,div_pos ha hsR,by positivity,?_⟩
  intro r
  let n := r/s
  change k*q^(n/2)*(1+Real.exp (v*ε*(n:ℝ))) +
    B*Real.exp (-d*(n:ℝ)*((n/2:ℕ):ℝ))*(1+Real.exp (c*(r:ℝ))) ≤
      M*Real.exp a*Real.exp (-(a/(s:ℝ))*(r:ℝ))
  have hrN : r ≤ s*n+s := by
    have hm := Nat.mod_lt r hs
    have he := Nat.div_add_mod r s
    dsimp [n]
    omega
  have hr : (r:ℝ) ≤ (s:ℝ)*(n:ℝ)+(s:ℝ) := by exact_mod_cast hrN
  have hvε : v*ε ≤ a := by
    dsimp [ε]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (show 0<1+v by linarith)).mpr
    nlinarith only [ha]
  have htiny : 1+Real.exp (v*ε*(n:ℝ)) ≤ 1+Real.exp (a*(n:ℝ)) := by
    exact add_le_add_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hvε (Nat.cast_nonneg n))) _
  have hwide : 1+Real.exp (c*(r:ℝ)) ≤ Real.exp u*(1+Real.exp (u*(n:ℝ))) := by
    have hu1 := Real.one_le_exp hu
    have he : Real.exp (c*(r:ℝ)) ≤ Real.exp (u+u*(n:ℝ)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hr hc
      dsimp [u]
      linarith only [h]
    rw [Real.exp_add] at he
    rw [mul_add,mul_one]
    exact add_le_add hu1 he
  calc
    _ ≤ k*q^(n/2)*(1+Real.exp (a*(n:ℝ))) +
        (B*Real.exp u)*Real.exp (-d*(n:ℝ)*((n/2:ℕ):ℝ))*(1+Real.exp (u*(n:ℝ))) := by
      apply add_le_add (mul_le_mul_of_nonneg_left htiny (mul_nonneg hk (pow_nonneg hq.le _)))
      convert mul_le_mul_of_nonneg_left hwide (show 0≤B*Real.exp (-d*(n:ℝ)*((n/2:ℕ):ℝ)) by positivity) using 1 <;> ring
    _ ≤ M*Real.exp (-a*(n:ℝ)) := by
      apply disorderedStopping_absorption n q a d u k (B*Real.exp u) hq ha _ hd hu hk (by positivity)
      dsimp [a]
      linarith
    _ ≤ M*Real.exp a*Real.exp (-(a/(s:ℝ))*(r:ℝ)) := by
      rw [mul_assoc M,←Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
      have h := mul_le_mul_of_nonneg_left hr (show 0≤a/(s:ℝ) by positivity)
      have hcancel : a/(s:ℝ)*(s:ℝ) = a := div_mul_cancel₀ _ hsR.ne'
      rw [mul_add,←mul_assoc,hcancel] at h
      linarith only [h]

end TFIMCKG
