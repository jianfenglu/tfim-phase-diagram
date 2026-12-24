module
public import TFIMCKG.ClassicalDiagonalDynamics

/-! Reversible one-site forms.  All rates here use one Poisson clock per site;
the form and entropy production have no extra volume factor. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix

abbrev ClassicalConfiguration (L : ℕ) := SpinConfig (Site L)

def classicalDirichlet {L : ℕ} (π : ClassicalConfiguration L → ℝ)
    (r : Site L → ClassicalConfiguration L → ℝ) (f : ClassicalConfiguration L → ℝ) : ℝ :=
  (1/2 : ℝ) * ∑ x, ∑ s, π s * r x s * (f (flip x s)-f s)^2

def classicalRelativeEntropy {Ω : Type*} [Fintype Ω] (π f : Ω → ℝ) : ℝ :=
  ∑ s, π s * f s * Real.log (f s)

def classicalLogEdgeForm {L : ℕ} (π : ClassicalConfiguration L → ℝ)
    (r : Site L → ClassicalConfiguration L → ℝ) (f : ClassicalConfiguration L → ℝ) : ℝ :=
  (1/2 : ℝ) * ∑ x, ∑ s, π s * r x s * (f (flip x s)-f s) *
    (Real.log (f (flip x s))-Real.log (f s))

theorem classical_flip_sum {L : ℕ} (x : Site L) (f : ClassicalConfiguration L → ℝ) :
    ∑ s, f (flip x s) = ∑ s, f s :=
  Equiv.sum_comp (⟨flip x, flip x, flip_flip x, flip_flip x⟩ : ClassicalConfiguration L ≃ ClassicalConfiguration L) f

theorem classical_bilinear_edge_sum {L : ℕ} (x : Site L) (w f g : ClassicalConfiguration L → ℝ)
    (hw : ∀s, w (flip x s) = w s) :
    (1/2 : ℝ) * (∑ s, w s * (f (flip x s)-f s) * (g (flip x s)-g s)) =
      ∑ s, w s * f s * (g s-g (flip x s)) := by
  let h (s : ClassicalConfiguration L) := w s * f s * (g s - g (flip x s))
  have he : ∑ s, w s * (f (flip x s)-f s)*(g (flip x s)-g s) =
      (∑ s, h (flip x s)) + ∑ s, h s := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    simp only [h,hw,flip_flip]
    ring
  rw [he,classical_flip_sum]
  change 1/2 * (_ + _) = ∑ s, h s
  ring

theorem classicalDirichlet_pairing {L : ℕ} (π : ClassicalConfiguration L → ℝ)
    (r : Site L → ClassicalConfiguration L → ℝ) (f : ClassicalConfiguration L → ℝ)
    (hdb : ∀x s, π (flip x s)*r x (flip x s) = π s*r x s) :
    classicalDirichlet π r f = ∑ x, ∑ s, π s*r x s*f s*(f s-f (flip x s)) := by
  unfold classicalDirichlet
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simpa only [sq,mul_assoc] using
    classical_bilinear_edge_sum x (fun s => π s*r x s) f f (hdb x)

theorem classicalLogEdgeForm_pairing {L : ℕ} (π : ClassicalConfiguration L → ℝ)
    (r : Site L → ClassicalConfiguration L → ℝ) (f : ClassicalConfiguration L → ℝ)
    (hdb : ∀x s, π (flip x s)*r x (flip x s) = π s*r x s) :
    classicalLogEdgeForm π r f =
      ∑ x, ∑ s, π s*r x s*f s*(Real.log (f s)-Real.log (f (flip x s))) := by
  unfold classicalLogEdgeForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact classical_bilinear_edge_sum x (fun s => π s*r x s) f (fun s => Real.log (f s)) (hdb x)

theorem classical_log_edge_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x-y)*(Real.log x-Real.log y) := by
  rcases le_total x y with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (Real.log_le_log hx h))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log hy h))

theorem classicalDirichlet_rate_mono {L : ℕ} (π : ClassicalConfiguration L → ℝ)
    (hπ : ∀s,0 ≤ π s) (r t : Site L → ClassicalConfiguration L → ℝ)
    (h : ∀x s, r x s ≤ t x s) (f : ClassicalConfiguration L → ℝ) :
    classicalDirichlet π r f ≤ classicalDirichlet π t f := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h x s) (hπ s)) (sq_nonneg _)

theorem classicalLogEdgeForm_rate_mono {L : ℕ} (π : ClassicalConfiguration L → ℝ)
    (hπ : ∀s,0 ≤ π s) (r t : Site L → ClassicalConfiguration L → ℝ)
    (h : ∀x s, r x s ≤ t x s) (f : ClassicalConfiguration L → ℝ) (hf : ∀s,0 < f s) :
    classicalLogEdgeForm π r f ≤ classicalLogEdgeForm π t f := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro s _
  rw [mul_assoc (π s*r x s),mul_assoc (π s*t x s)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h x s) (hπ s))
    (classical_log_edge_nonneg (hf _) (hf _))

end TFIMCKG

