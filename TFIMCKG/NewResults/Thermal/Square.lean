module

public import TFIMCKG.NewResults.Thermal.Defect
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Square estimates in the original Hamiltonian notation

Appendix I.3, L4576–4591 and L4617–4636. The normalized pressure
defect is half of the four-copy log difference. The unsigned and
critical signed bounds can use one pressure constant by taking
the larger of their two uniform constants.
-/

public section
namespace TFIMCKG

theorem thermalSquareDefect_half {L : ℕ} (hL : 3 ≤ L) (K g : ℝ) :
    thermalSquareDefect K g L / 2 =
      2 * Real.log (partitionFunction (hamiltonian L .periodic K g)) -
      (1/2) * Real.log (partitionFunction (hamiltonian (2*L) .periodic K g)) := by
  rw [thermalSquareDefect,thermalCylinderLogZ_square hL,
    thermalCylinderLogZ_square (by omega : 3 ≤ L+L),two_mul L]
  ring

theorem thermal_pressure_defect {G : ℝ} (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ, 0 ≤ g → g ≤ G → ∀ K : ℝ, 0 ≤ K →
      ∀ L : ℕ, 3 ≤ L →
        let E := 2 * Real.log (partitionFunction (hamiltonian L .periodic K g)) -
          (1/2) * Real.log (partitionFunction (hamiltonian (2*L) .periodic K g))
        0 ≤ E ∧ E ≤ C := by
  obtain ⟨A,hA,h⟩ := exists_uniform_thermalSquareDefect hG
  refine ⟨A/2,by positivity,fun g hg hgG K hK L hL => ?_⟩
  dsimp only
  rw [← thermalSquareDefect_half hL]
  obtain ⟨hl,hr⟩ := h g hg hgG K hK L (by omega)
  exact ⟨by positivity,div_le_div_of_nonneg_right hr zero_le_two⟩

/-- Equation (I.7) at fixed spatial size, with the coefficient one half. -/
theorem thermalSeamLoss_recurrence {K g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g)
    {L : ℕ} (hL : 3 ≤ L) :
    thermalSeamLoss K g K L L ≤ (1/2) * thermalSeamLoss K g K (2*L) (2*L) +
      (2 * Real.log (partitionFunction (hamiltonian L .periodic K g)) -
        (1/2) * Real.log (partitionFunction (hamiltonian (2*L) .periodic K g))) := by
  rw [← thermalSquareDefect_half hL,two_mul L]
  linarith only [thermalSeamLoss_double hK hg (by omega : 1 ≤ L)]

/-- Equations (I.3) and (I.4) with the same C and the mesh doubling
factor b. Decreasing b preserves both lower comparisons. -/
theorem thermal_pressure_twist_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    {G : ℝ} (hG : 0 ≤ G) :
    ∃ b C : ℝ, 0 < b ∧ b ≤ 1 ∧ C = 3/2 * Real.log (1/b) ∧
      (∀ g : ℝ, 0 < g → g ≤ G → ∀ K : ℝ, 0 ≤ K → ∀ M L : ℕ, 3 ≤ L →
        b * Real.exp (cylinderLogZ K g K K M L L)^2 ≤ Real.exp (diamondLogZ K g M L) ∧
        b * Real.exp (diamondLogZ K g M L)^2 ≤
          Real.exp (cylinderLogZ K g K K M (L+L) (L+L))) ∧
      ∀ g : ℝ, 0 ≤ g → g ≤ G → ∀ K : ℝ, 0 ≤ K → ∀ L : ℕ, 3 ≤ L →
        let E := 2 * Real.log (partitionFunction (hamiltonian L .periodic K g)) -
          (1/2) * Real.log (partitionFunction (hamiltonian (2*L) .periodic K g))
        0 ≤ E ∧ E ≤ C ∧ (K ≤ tfimThermalCriticalCoupling g →
          thermalSeamLoss K g K L L ≤ 2*C ∧
          Real.exp (-2*C) ≤ partitionFunction (graphTFIM (cylinderSrc (w := L) (h := L))
            cylinderDst (cylinderCoupling K (-K) K) g) /
              partitionFunction (hamiltonian L .periodic K g)) := by
  obtain ⟨a,ha,ha',hm⟩ := exists_mesh_doubling hG
  obtain ⟨A,_,hA⟩ := thermal_pressure_defect hG
  obtain ⟨B,_,hB⟩ := exists_uniform_thermalSeamLoss_of_inputs hBG hG
  let b := min a (Real.exp (-(2 * max A B)/3))
  let C := 3/2 * Real.log (1/b)
  have hb : 0 < b := by unfold b; positivity
  have hba : b ≤ a := min_le_left _ _
  have he : max A B ≤ C := by
    have h := Real.log_le_log hb (min_le_right a (Real.exp (-(2 * max A B)/3)))
    rw [Real.log_exp] at h
    rw [show C = 3/2 * Real.log (1/b) by rfl,one_div,Real.log_inv]
    linarith only [h]
  refine ⟨b,C,hb,hba.trans ha',rfl,fun g hg hgG K hK M L hL => ?_,
    fun g hg hgG K hK L hL => ?_⟩
  · obtain ⟨h₁,_,h₂⟩ := hm g hg hgG K hK M L (by omega)
    exact ⟨(mul_le_mul_of_nonneg_right hba (sq_nonneg _)).trans h₁,
      (mul_le_mul_of_nonneg_right hba (sq_nonneg _)).trans h₂⟩
  · obtain ⟨hl,hr⟩ := hA g hg hgG K hK L hL
    have hu := hr.trans ((le_max_left A B).trans he)
    refine ⟨hl,hu,fun hk => ?_⟩
    have ht := (hB g hg hgG K hK hk L hL).2.trans ((le_max_right A B).trans he)
    have h' : thermalSeamLoss K g K L L ≤ 2*C := by linarith only [ht,hl,hu]
    rw [← exp_neg_thermalSeamLoss_square hL K g hg,Real.exp_le_exp]
    exact ⟨h',by linarith only [h']⟩

end TFIMCKG
