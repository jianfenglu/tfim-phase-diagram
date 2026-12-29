module
public import TFIMCKG.Unconditional.CDL.Divided
public import TFIMCKG.Unconditional.CDL.Fourier

/-! # The scalar one-pair kernel

This is the factorization of Chen–Ding–Lu, Appendix C.4. Divided differences
implement the averaged derivative, including at coincident arguments.
The zero trial eigenvalues are covered by the linear witnesses. -/

@[expose] public noncomputable section
namespace TFIMCKG.CDL
open Filter
open scoped Topology

/-- With `l = log |x| - log |y|` the following is the coefficient in (C.22).
Products with a zero eigenvalue use the real logarithm's value at zero. -/
def logKernel (l : ℝ) (x y a c : ℂ) : ℂ :=
  2 * (((l-a) + (l+c)) * x*y - phi (a+c) * (Complex.exp (-a)*x^2 - Complex.exp (-c)*y^2))

/-- The scalar factor of a weighted commutator in the trial basis. -/
def gradient (a x y : ℂ) : ℂ :=
  Complex.exp (a/2) * y - Complex.exp (-(a/2)) * x

private def factor (f : ℂ → ℂ) (l : ℝ) (a c : ℂ) : ℂ :=
  2 * theta (a+c) * dslope f (l-a) (l+c)

private theorem gradient_factor (a x y : ℂ) :
    gradient a x y = Complex.exp (a/2) * (y - Complex.exp (-a) * x) := by
  rw [gradient, mul_sub, ← mul_assoc, ← Complex.exp_add, show a/2 + -a = -(a/2) by ring]

private theorem balance (f : ℂ → ℂ) (l : ℝ) (x y a c : ℂ) :
    factor f l a c * gradient a x y * gradient c y x =
      2 * phi (a+c) * dslope f (l-a) (l+c) *
        (y - Complex.exp (-a)*x) * (x - Complex.exp (-c)*y) := by
  have he : Complex.exp (-((a+c)/2)) * Complex.exp (a/2) * Complex.exp (c/2) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, show -((a+c)/2)+a/2+c/2 = 0 by ring, Complex.exp_zero]
  rw [factor, theta, gradient_factor, gradient_factor]
  conv_rhs => rw [← one_mul (2 * phi (a+c)), ← he]
  ring

private theorem cancel_factors {x y a c l A B U V D P : ℂ}
    (h₁ : (y-A*x) * U = -(l-a) * (y+A*x))
    (h₂ : (x-B*y) * V = (l+c) * (x+B*y))
    (hD : (a+c)*D = V-U) (hP : P * (1-A*B) = a+c) (hne : a+c ≠ 0) :
    2 * (((l-a)+(l+c))*x*y - P*(A*x^2-B*y^2)) = 2*P*D*(y-A*x)*(x-B*y) := by
  have hd : (a+c)*D*(y-A*x)*(x-B*y) =
      ((l-a)+(l+c))*x*y*(1-A*B) - (a+c)*(A*x^2-B*y^2) := by
    rw [hD]
    linear_combination (y-A*x)*h₂ - (x-B*y)*h₁
  apply mul_left_cancel₀ hne
  linear_combination -2*P*hd - 2*((l-a)+(l+c))*x*y*hP

variable {M l : ℝ} {x y : ℂ} {f : ℂ → ℂ}

private theorem factor_right (hf : ShapeWitness M l x y f) {a : ℂ} (ha : a ∈ strip 1) :
    DifferentiableOn ℂ (factor f l a) (strip 1) := by
  have hd := (Complex.differentiableOn_dslope
    ((strip_open 1).mem_nhds (strip_real_sub l ha))).mpr hf.diff
  have ht : DifferentiableOn ℂ (fun c => theta (a+c)) (strip 1) :=
    theta_diff.comp (differentiableOn_id.const_add a)
      (fun _ hc => strip_widen (strip_add ha hc) (by norm_num))
  exact (ht.const_mul 2).mul (hd.comp (differentiableOn_id.const_add _)
    (fun _ hc => strip_real_add l hc))

private theorem factor_left (hf : ShapeWitness M l x y f) {c : ℂ} (hc : c ∈ strip 1) :
    DifferentiableOn ℂ (fun a => factor f l a c) (strip 1) := by
  have hd := (Complex.differentiableOn_dslope
    ((strip_open 1).mem_nhds (strip_real_add l hc))).mpr hf.diff
  have ht : DifferentiableOn ℂ (fun a => theta (a+c)) (strip 1) :=
    theta_diff.comp (differentiableOn_id.add_const c)
      (fun _ ha => strip_widen (strip_add ha hc) (by norm_num))
  simp only [factor, dslope_flip f _ (l+c)]
  exact (ht.const_mul 2).mul (hd.comp (differentiableOn_id.const_sub _)
    (fun _ ha => strip_real_sub l ha))

private theorem factorization_ne (hf : ShapeWitness M l x y f)
    {a c : ℂ} (ha : a ∈ strip 1) (hc : c ∈ strip 1) (hne : a+c ≠ 0) :
    logKernel l x y a c = factor f l a c * gradient a x y * gradient c y x := by
  have hd := sub_smul_dslope f ((l:ℂ)-a) ((l:ℂ)+c)
  rw [smul_eq_mul, show (l:ℂ)+c - (l-a) = a+c by ring] at hd
  have hp := phi_mul (strip_widen (strip_add ha hc) (by norm_num : (2:ℝ) ≤ 3))
  rw [neg_add, Complex.exp_add] at hp
  rw [balance]
  exact cancel_factors (hf.left a ha) (hf.right c hc) hd hp hne

private theorem factorization (hf : ShapeWitness M l x y f)
    {a c : ℂ} (ha : a ∈ strip 1) (hc : c ∈ strip 1) :
    logKernel l x y a c = factor f l a c * gradient a x y * gradient c y x := by
  by_cases he : a+c = 0
  · have h₁ : ContinuousAt (logKernel l x y a) c := by
      have hp : ContinuousAt (fun w => phi (a+w)) c :=
        (phi_diff.continuousOn.continuousAt ((strip_open 3).mem_nhds
          (strip_widen (strip_add ha hc) (by norm_num)))).comp
          (continuousAt_const.add continuousAt_id)
      unfold logKernel
      fun_prop
    have h₂ : ContinuousAt (fun w => factor f l a w * gradient a x y * gradient w y x) c := by
      have ht := (factor_right hf ha).continuousOn.continuousAt ((strip_open 1).mem_nhds hc)
      exact (ht.mul continuousAt_const).mul (by unfold gradient; fun_prop)
    apply tendsto_nhds_unique_of_eventuallyEq (h₁.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {c}ᶜ))) (h₂.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((strip_open 1).mem_nhds hc)] with w hw hw'
    exact factorization_ne hf ha hw' (fun h => hw (add_left_cancel (h.trans he.symm)))
  exact factorization_ne hf ha hc he

/-- Dimension-independent bounded, separately holomorphic factorization. -/
theorem kernel_factorization :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : ℝ, ∃ F : ℂ → ℂ → ℂ,
      (∀ a ∈ strip 1, BoundedStrip (F a) B) ∧
      (∀ c ∈ strip 1, BoundedStrip (fun a => F a c) B) ∧
      ∀ a c : ℝ, logKernel (Real.log x - Real.log y) x y a c =
        F a c * gradient a x y * gradient c y x := by
  obtain ⟨M,hM,hm⟩ := exists_shape
  obtain ⟨T,hT,ht⟩ := theta_bound
  refine ⟨2*T*M, by positivity, ?_⟩
  intro x y
  obtain ⟨f,hf⟩ := hm x y
  let l := Real.log x - Real.log y
  have h (a : ℂ) (ha : a ∈ strip 1) (c : ℂ) (hc : c ∈ strip 1) :
      ‖factor f l a c‖ ≤ 2*T*M := by
    rw [factor, norm_mul, norm_mul, Complex.norm_ofNat]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (ht _ (strip_add ha hc)) (by norm_num))
      (hf.bound _ (strip_real_sub l ha) _ (strip_real_add l hc)) (norm_nonneg _) (by positivity)
  exact ⟨factor f l, fun _ ha => ⟨by positivity, factor_right hf ha, h _ ha⟩,
    fun _ hc => ⟨by positivity, factor_left hf hc, fun _ ha => h _ ha _ hc⟩,
    fun a c => factorization hf (mem_strip_real a) (mem_strip_real c)⟩

end TFIMCKG.CDL
