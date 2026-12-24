module

public import TFIMCKG.NewResults.Mask.Weights
import TFIMCKG.NewResults.Mask.Lattice
import TFIMCKG.NewResults.Mask.Signed
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Four-functions comparisons for finite Ising masks

Appendix K.1 and K.2, pp. 146–147, L5533 and L5558. A nonnegative
field insertion passes to the larger mask. A signed bond multiplier
at zero field passes to the smaller mask. Complementation interchanges
these two orders for the second color.
-/

public noncomputable section
namespace TFIMCKG

variable {V E : Type}

section
variable (s d : E → V) {J : E → ℝ} {a : V → ℝ}

theorem maskBonds_nonneg (hJ : 0 ≤ J) (c : SpinConfig V) : 0 ≤ maskBonds s d J c :=
  fun e => ite_nonneg (hJ e) le_rfl

theorem maskField_nonneg (ha : 0 ≤ a) (c : SpinConfig V) : 0 ≤ maskField a c :=
  fun v => ite_nonneg (ha v) le_rfl

theorem maskBonds_mono (hJ : 0 ≤ J) : Monotone (maskBonds s d J) := by
  intro c t h e
  unfold maskBonds
  by_cases hc : c (s e) ∧ c (d e)
  · rw [ite_eq_left hc,
      ite_eq_left ⟨Bool.le_iff_imp.mp (h _) hc.1, Bool.le_iff_imp.mp (h _) hc.2⟩]
  · rw [ite_eq_right hc]
    exact ite_nonneg (hJ e) le_rfl

theorem maskField_mono (ha : 0 ≤ a) : Monotone (maskField a) := by
  intro c t h v
  unfold maskField
  by_cases hc : c v
  · rw [ite_eq_left hc, ite_eq_left (Bool.le_iff_imp.mp (h v) hc)]
  · rw [ite_eq_right hc]
    exact ite_nonneg (ha v) le_rfl

/-- Internal bonds commute with intersection. A union can create new bonds
between the two parts, so for unions we use monotonicity. -/
theorem maskBonds_inf (hJ : 0 ≤ J) (c t : SpinConfig V) :
    maskBonds s d J (c ⊓ t) = maskBonds s d J c ⊓ maskBonds s d J t := by
  funext e
  have h : ((c ⊓ t) (s e) ∧ (c ⊓ t) (d e)) ↔
      (c (s e) ∧ c (d e)) ∧ (t (s e) ∧ t (d e)) := by
    simp only [Pi.inf_apply, Bool.inf_eq_band, Bool.and_eq_true_iff]
    exact and_and_and_comm
  rw [Pi.inf_apply]
  simp only [maskBonds, h]
  by_cases hc : c (s e) ∧ c (d e)
  · simp only [hc, true_and, ite_true]
    refine (inf_eq_right.mpr ?_).symm
    split
    · exact le_rfl
    · exact hJ e
  · simp only [hc, false_and, ite_false]
    exact (inf_eq_left.mpr (ite_nonneg (hJ e) le_rfl)).symm

end

private theorem four_functions_exp {α : Type} [Fintype α] [DistribLattice α]
    {f g u v : α → ℝ} (h : ∀ c t, f c + g t ≤ u (c ⊓ t) + v (c ⊔ t)) :
    (∑ c, Real.exp (f c)) * (∑ t, Real.exp (g t)) ≤
      (∑ c, Real.exp (u c)) * (∑ t, Real.exp (v t)) := by
  refine four_functions_theorem_univ _ _ _ _ (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le) (fun c t => ?_)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  exact h c t

variable [Fintype V] [Fintype E] [DecidableEq V] (s d : E → V)

/-- An insertion on one mask can be moved to the union while passing
the other, zero-field partition to the intersection. -/
theorem maskLogZ_field_le {J : E → ℝ} {a : V → ℝ} (hJ : 0 ≤ J) (ha : 0 ≤ a)
    (c t : SpinConfig V) :
    maskLogZ s d J a c + maskLogZ s d J 0 t ≤
      maskLogZ s d J 0 (c ⊓ t) + maskLogZ s d J a (c ⊔ t) := by
  have hc := maskBonds_nonneg s d hJ c
  have he := maskField_nonneg ha c
  have h := fieldLogZ_supermodular s d hc (maskBonds_nonneg s d hJ t) he
    (le_rfl : (0 : V → ℝ) ≤ 0)
  rw [← maskBonds_inf s d hJ, inf_eq_right.mpr he, sup_eq_left.mpr he] at h
  simp only [maskLogZ, maskField_zero]
  have hm := maskBonds_mono s d hJ
  exact h.trans (add_le_add le_rfl (fieldLogZ_mono_nonneg s d (hc.trans le_sup_left) he
    (sup_le (hm le_sup_left) (hm le_sup_right)) (maskField_mono ha le_sup_left)))

/-- In the first color the signed ratio decreases, so it can be moved to
the intersection in the four-functions comparison. -/
theorem maskLogZ_signed_le {J σ : E → ℝ} (hJ : 0 ≤ J) (hσ : ∀ e, |σ e| ≤ 1)
    (c t : SpinConfig V) :
    maskLogZ s d (σ * J) 0 c + maskLogZ s d J 0 t ≤
      maskLogZ s d (σ * J) 0 (c ⊓ t) + maskLogZ s d J 0 (c ⊔ t) := by
  have hs := fieldLogZ_signed_ratio_antitone s d (maskBonds_nonneg s d hJ (c ⊓ t))
    (maskBonds_mono s d hJ inf_le_left) hσ
  have h := maskLogZ_field_le s d hJ le_rfl c t
  simp only [maskLogZ, maskField_zero, maskBonds_mul] at h ⊢
  linarith only [hs, h]

/-- Opposite-color field insertions have nonpositive covariance. -/
theorem maskSum_opposite_le {J : E → ℝ} {a b : V → ℝ}
    (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    maskSum s d J J a b * maskSum s d J J 0 0 ≤
      maskSum s d J J a 0 * maskSum s d J J 0 b := by
  rw [mul_comm (maskSum s d J J a 0)]
  unfold maskSum
  apply four_functions_exp
  intro c t
  have h := maskLogZ_field_le s d hJ hb cᶜ tᶜ
  rw [← compl_sup, ← compl_inf, add_comm (maskLogZ s d J 0 (c ⊔ t)ᶜ)] at h
  rw [add_add_add_comm, add_add_add_comm (maskLogZ s d J 0 (c ⊓ t))]
  exact add_le_add (maskLogZ_field_le s d hJ ha c t) h

/-- Signed bonds in the first color and a nonnegative field in the second
color give nonnegative covariance. -/
theorem maskSum_signed_le {J : E → ℝ} {b : V → ℝ} {σ : E → ℝ}
    (hJ : 0 ≤ J) (hb : 0 ≤ b) (hσ : ∀ e, |σ e| ≤ 1) :
    maskSum s d (σ * J) J 0 0 * maskSum s d J J 0 b ≤
      maskSum s d (σ * J) J 0 b * maskSum s d J J 0 0 := by
  unfold maskSum
  apply four_functions_exp
  intro c t
  have h := maskLogZ_field_le s d hJ hb tᶜ cᶜ
  rw [← compl_sup, ← compl_inf, sup_comm t c, inf_comm t c,
    add_comm (maskLogZ s d J b tᶜ), add_comm (maskLogZ s d J 0 (c ⊔ t)ᶜ)] at h
  rw [add_add_add_comm, add_add_add_comm (maskLogZ s d (σ * J) 0 (c ⊓ t))]
  exact add_le_add (maskLogZ_signed_le s d hJ hσ c t) h

end TFIMCKG
