module

public import TFIMCKG.Hamiltonian
public import Mathlib.Analysis.CStarAlgebra.Matrix
import TFIMCKG.SpinCutGeometry
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! The bond count and Hamiltonian norm used on p. 163, L5929. -/

public section

namespace TFIMCKG

open scoped Matrix.Norms.L2Operator

/-- Each bond has two distinct endpoints, and each site occurs at most four times. -/
theorem card_bonds_le_two_mul_sq (L : ℕ) (b : Boundary) :
    (bonds L b).card ≤ 2 * L ^ 2 := by
  have h : (bonds L b).card * 2 ≤ (Finset.univ : Finset (Site L)).card * 4 := by
    refine Finset.card_mul_le_card_mul (fun e x => x ∈ e) ?_
      (fun x _ => card_tfim_bonds_at_site_le_four b x)
    intro e he
    rw [Finset.bipartiteAbove, Finset.filter_univ_mem, card_bond he]
  rw [Finset.card_univ, card_site] at h
  omega

/-- Spectral norm estimate for either boundary, including the small periodic graphs. -/
theorem norm_hamiltonian_le_two_mul_abs_add_abs (L : ℕ) (b : Boundary) (K g : ℝ) :
    ‖hamiltonian L b K g‖ ≤ (2 * |K| + |g|) * (L : ℝ) ^ 2 := by
  rw [hamiltonian_eq_spinCut_sum]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_)
  simp only [norm_cutBondTerm_spectral, norm_cutFieldTerm_spectral, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, card_site, Nat.cast_pow]
  have hc : ((bonds L b).card : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by
    exact_mod_cast card_bonds_le_two_mul_sq L b
  calc
    _ ≤ 2 * (L : ℝ) ^ 2 * |K| + (L : ℝ) ^ 2 * |g| :=
      add_le_add_left (mul_le_mul_of_nonneg_right hc (abs_nonneg K)) _
    _ = _ := by ring

end TFIMCKG
