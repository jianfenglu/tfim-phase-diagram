module

public import TFIMCKG.NewResults.Packing.Flip

/-!
# Spectral weights of the odd trace

Appendix J.3.6, p. 126, L5055–5063. The squared norms of the projected modes
give nonnegative weights for the normalized odd trace on each finite mesh.
The modes themselves need not have definite parity.
-/

@[expose] public noncomputable section

namespace TFIMCKG.TransferSpectrum

variable {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}
  (S : TransferSpectrum T) {P : Equiv.Perm X}

/-- Squared norm of the component of a mode selected by `(I - P) / 2`. -/
def oddWeight (P : Equiv.Perm X) (i : X) : ℝ :=
  ∑ x, ((S.mode i x - S.mode i (P x)) / 2) ^ 2

theorem oddWeight_nonneg (P : Equiv.Perm X) (i : X) : 0 ≤ S.oddWeight P i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The odd trace is a moment of the ratios with weights independent of the height. -/
theorem oddMass_eq_sum_oddWeight (hP : Function.Involutive P)
    (hT : ∀ (n : ℕ) (x y : X), (T ^ n) (P x) (P y) = (T ^ n) x y) (n : ℕ) :
    S.oddMass P n = ∑ i, S.oddWeight P i * S.ratio i ^ n := by
  rw [oddMass, Matrix.trace, ← Finset.sum_sub_distrib, Finset.sum_div]
  simp only [Matrix.diag_apply, oddWeight, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i x => ((S.mode i x - S.mode i (P x)) / 2) ^ 2 * S.ratio i ^ n)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hv := S.vec_eq_of_diag (fun k => hT k x x)
  have hx : (T ^ n) (P x) x = (T ^ n) x (P x) := by
    simpa only [hP x] using hT n x (P x)
  have hr := S.root_pos
  have he : ((T ^ n) x x - (T ^ n) x (P x)) / (2 * S.root ^ n) =
      (((T ^ n) x x - (T ^ n) x (P x)) -
        ((T ^ n) (P x) x - (T ^ n) (P x) (P x))) / (4 * S.root ^ n) := by
    rw [hx, hT]
    field_simp
    ring
  rw [he, div_eq_iff (by positivity)]
  simp only [S.power, hv, ← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end TFIMCKG.TransferSpectrum
