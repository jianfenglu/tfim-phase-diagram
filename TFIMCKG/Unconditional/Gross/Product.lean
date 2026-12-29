module
public import TFIMCKG.Unconditional.Gross.FourthMoment
public import TFIMCKG.Unconditional.Gross.Entropy

/-! The qubit product Gross inequality at the zero Hamiltonian. The
coefficient on the right uses the project's unrescaled excitation count. -/

public section
namespace TFIMCKG.Gross
open scoped Matrix BigOperators Matrix.Norms.L2Operator

/-- A uniform constant in the normalized product Pauli frame. -/
theorem product_entropy {L : ℕ} (Y : SpinCutMatrix (Site L))
    (hY : Y.IsHermitian) (hn : ‖gaussianVectorizeEquiv _ Y‖ = 1) :
    squaredTransportEntropy Y (gibbsSqrt 0 Matrix.isHermitian_zero) ≤
      (4 * Real.log 3) * excitationNumberMass excitationSites
        (WithLp.ofLp ((exteriorTiltProductONB (Site L)).repr (gaussianVectorizeEquiv _ Y))) := by
  let E := gaussianVectorizeEquiv (SpinConfig (Site L))
  let B := exteriorTiltProductONB (Site L)
  let M (z : ExcConfig (Site L)) := E.symm (B z)
  let u := WithLp.ofLp (B.repr (E Y))
  let a (z : ExcConfig (Site L)) := (excitationSites z).card * Real.log 3
  have hM (z) : E (M z) = B z := E.apply_symm_apply _
  have hu : ∑ z, ‖u z‖^2 = 1 := by
    unfold u
    rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, hn, one_pow]
  have hB : ∑ z, u z • M z = Y := by
    apply E.injective
    simp only [map_sum, map_smul, hM]
    exact B.sum_repr (E Y)
  have hpair (z) : inner ℂ (E (M z)) (E Y) = u z := by
    rw [hM]
    exact (B.repr_apply_apply (E Y) z).symm
  have hd : 0 < (Fintype.card (SpinConfig (Site L)) : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  rw [zero_gibbs_entropy hY hn]
  refine (matrix_entropy_of_fourth_moment hY hn hd M u a hB hpair ?_ ?_).trans_eq ?_
  · intro v hv
    rw [synthesis_norm M B hM]
    simp only [hv, hu, le_refl]
  · exact fun v hv => product_fourth_moment u v hu hv
  · change 4 * ∑ z, ‖u z‖^2 * a z = (4 * Real.log 3) * excitationNumberMass excitationSites u
    rw [excitationNumberMass, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold a
    ring

end TFIMCKG.Gross
