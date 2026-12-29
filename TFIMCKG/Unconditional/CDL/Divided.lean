module
public import TFIMCKG.Unconditional.CDL.Symbols
public import Mathlib.Analysis.Complex.Schwarz

/-! # Uniform divided differences

For nearby arguments use the Schwarz lemma on a disk of radius one.
For distant arguments the uniform remainder bound suffices. Both cases
include a signed trial operator, and zero eigenvalues use linear functions. -/

@[expose] public noncomputable section
namespace TFIMCKG.CDL
open Metric

theorem strip_widen {z : ℂ} {r s : ℝ} (hz : z ∈ strip r) (h : r ≤ s) : z ∈ strip s :=
  lt_of_lt_of_le hz h

theorem strip_add {z w : ℂ} (hz : z ∈ strip 1) (hw : w ∈ strip 1) : z+w ∈ strip 2 := by
  change |(z+w).im| < 2
  rw [Complex.add_im]
  linarith only [abs_add_le z.im w.im, show |z.im| < 1 from hz, show |w.im| < 1 from hw]

theorem strip_real_sub (l : ℝ) {z : ℂ} (hz : z ∈ strip 1) : (l:ℂ)-z ∈ strip 1 := by
  simpa [strip] using hz

theorem strip_real_add (l : ℝ) {z : ℂ} (hz : z ∈ strip 1) : (l:ℂ)+z ∈ strip 1 := by
  simpa [strip] using hz

theorem dslope_flip (f : ℂ → ℂ) (z w : ℂ) : dslope f z w = dslope f w z := by
  by_cases h : w = z
  · rw [h]
  rw [dslope_of_ne _ h, dslope_of_ne _ (Ne.symm h), slope_comm]

private theorem dslope_bound {f : ℂ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hd : DifferentiableOn ℂ f (strip 2))
    (hg : ∀ z ∈ strip 2, ∀ w ∈ strip 2, ‖f w - f z‖ ≤ K + ‖w-z‖)
    (z : ℂ) (hz : z ∈ strip 1) (w : ℂ) (hw : w ∈ strip 1) :
    ‖dslope f z w‖ ≤ K + 1 := by
  have hz' := strip_widen hz (by norm_num : (1:ℝ) ≤ 2)
  by_cases h : w ∈ ball z 1
  · have hsub : ball z 1 ⊆ strip 2 := by
      intro v hv
      have h₁ : ‖v-z‖ < 1 := by rwa [← dist_eq_norm_sub]
      have h₂ : v-z ∈ strip 1 := lt_of_le_of_lt (Complex.abs_im_le_norm _) h₁
      simpa using strip_add h₂ hz
    have hh : Set.MapsTo f (ball z 1) (closedBall (f z) (K+1)) := by
      intro v hv
      rw [mem_closedBall, dist_eq_norm_sub]
      exact (hg z hz' v (hsub hv)).trans (add_le_add_right
        (by rw [← dist_eq_norm_sub]; exact (mem_ball.mp hv).le) K)
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball (hd.mono hsub) hh h
  have h₁ : 1 ≤ ‖w-z‖ := by rw [← dist_eq_norm_sub]; exact le_of_not_gt h
  have h₂ := hg z hz' w (strip_widen hw (by norm_num))
  have he := congrArg norm (sub_smul_dslope f z w)
  rw [norm_smul] at he
  exact le_of_mul_le_mul_left (by linarith only [h₂, he, mul_le_mul_of_nonneg_left h₁ hK])
    (zero_lt_one.trans_le h₁)

private theorem shape_slope {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ strip 1, ∀ w ∈ strip 1, ‖dslope (shape s) z w‖ ≤ M := by
  obtain ⟨K, hK, hb⟩ := shape_bound hs
  refine ⟨2*K+1, by positivity, dslope_bound (by positivity)
    ((shape_diff s).mono (fun _ h => strip_widen h (by norm_num))) ?_⟩
  intro z hz w hw
  have hc : ‖(↑|w.re|:ℂ) - ↑|z.re|‖ ≤ ‖w-z‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_abs_sub_abs_le _ _).trans (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _)
  have hh := norm_sub_le_norm_sub_add_norm_sub (shape s w) (↑|w.re|:ℂ) (shape s z)
  have hh' := norm_sub_le_norm_sub_add_norm_sub (↑|w.re|:ℂ) (↑|z.re|:ℂ) (shape s z)
  rw [norm_sub_rev (↑|z.re|:ℂ) (shape s z)] at hh'
  linarith only [hh, hh', hc, hb z hz, hb w hw]

/-- An auxiliary function for two fixed trial eigenvalues. The two identities
are the two cancellations of the one-pair kernel before dividing differences. -/
structure ShapeWitness (M l : ℝ) (x y : ℂ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f (strip 1)
  bound : ∀ z ∈ strip 1, ∀ w ∈ strip 1, ‖dslope f z w‖ ≤ M
  left : ∀ a ∈ strip 1, (y - Complex.exp (-a) * x) * f (l-a) =
    -(l-a) * (y + Complex.exp (-a) * x)
  right : ∀ c ∈ strip 1, (x - Complex.exp (-c) * y) * f (l+c) =
    (l+c) * (x + Complex.exp (-c) * y)

private theorem shape_witness {s : ℂ} {M l : ℝ} {x y : ℂ} (hs : s = 1 ∨ s = -1)
    (hb : ∀ z ∈ strip 1, ∀ w ∈ strip 1, ‖dslope (shape s) z w‖ ≤ M)
    (hxy : x = s * Complex.exp l * y) : ShapeWitness M l x y (shape s) := by
  refine ⟨(shape_diff s).mono (fun _ h => strip_widen h (by norm_num)), hb, ?_, ?_⟩
  · intro a ha
    have he : Complex.exp (-a) * x = s * Complex.exp (l-a) * y := by
      rw [hxy, sub_eq_add_neg, Complex.exp_add]
      ring
    rw [he]
    have h := shape_mul hs (strip_widen (strip_real_sub l ha) (by norm_num))
    rcases hs with rfl | rfl
    · linear_combination -y * h
    · linear_combination y * h
  · intro c hc
    have he : x = s * Complex.exp (l+c) * (Complex.exp (-c) * y) := by
      rw [hxy, ← mul_assoc, mul_assoc s (Complex.exp _) (Complex.exp _), ← Complex.exp_add,
        add_neg_cancel_right]
    rw [he]
    have h := shape_mul hs (strip_widen (strip_real_add l hc) (by norm_num))
    rcases hs with rfl | rfl
    · linear_combination (Complex.exp (-c) * y) * h
    · linear_combination -(Complex.exp (-c) * y) * h

private theorem linear_slope (s : ℂ) (hs : ‖s‖ = 1) {M : ℝ} (hM : 1 ≤ M) :
    ∀ z ∈ strip 1, ∀ w ∈ strip 1, ‖dslope (fun u => s*u) z w‖ ≤ M := by
  intro z hz w hw
  refine le_trans ?_ hM
  have hd : DifferentiableOn ℂ (fun u : ℂ => s*u) (strip 2) := by fun_prop
  simpa using dslope_bound (le_refl (0:ℝ)) hd
    (fun u _ v _ => by rw [← mul_sub, norm_mul, hs, one_mul, zero_add]) z hz w hw

private theorem signed_ratio {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (x:ℂ) = s * Complex.exp ↑(Real.log x - Real.log y) * (y:ℂ) := by
  let l := Real.log x - Real.log y
  have he : |x| = |Real.exp l * y| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), show l = _ from rfl, Real.exp_sub,
      Real.exp_log_eq_abs hx, Real.exp_log_eq_abs hy, div_mul_cancel₀ _ (abs_ne_zero.mpr hy)]
  rcases abs_eq_abs.mp he with h | h
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [one_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal h
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [neg_one_mul, neg_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
    exact congrArg Complex.ofReal h

theorem exists_shape :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : ℝ, ∃ f : ℂ → ℂ, ShapeWitness M (Real.log x - Real.log y) x y f := by
  obtain ⟨P, _, hP⟩ := shape_slope (s := 1) (Or.inl rfl)
  obtain ⟨N, _, hN⟩ := shape_slope (s := -1) (Or.inr rfl)
  let M := max 1 (max P N)
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨M, zero_le_one.trans hM, ?_⟩
  intro x y
  by_cases hx : x = 0
  · refine ⟨fun z => (-1:ℂ)*z, by fun_prop, linear_slope _ (by simp) hM, ?_, ?_⟩
    all_goals intro _ _; rw [hx, Complex.ofReal_zero]; ring
  by_cases hy : y = 0
  · refine ⟨fun z => (1:ℂ)*z, by fun_prop, linear_slope _ (by simp) hM, ?_, ?_⟩
    all_goals intro _ _; rw [hy, Complex.ofReal_zero]; ring
  obtain ⟨s, hs, he⟩ := signed_ratio hx hy
  refine ⟨shape s, shape_witness hs ?_ he⟩
  intro z hz w hw
  apply le_trans _ (le_max_right _ _)
  rcases hs with rfl | rfl
  · exact (hP z hz w hw).trans (le_max_left _ _)
  · exact (hN z hz w hw).trans (le_max_right _ _)

end TFIMCKG.CDL
