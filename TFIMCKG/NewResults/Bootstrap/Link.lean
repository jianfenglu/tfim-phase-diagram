module

public import TFIMCKG.FieldCutThermalCriticalRates

/-!
# A critical link in a free square

Appendix I.4.1, p. 112, L4643–4647. Count all exit bonds, including
the two exits at each corner. The selected boundary endpoint is fixed
before passing to the finite time mesh.
-/

public section
namespace TFIMCKG

open Filter
open scoped Topology

/-- The critical same-clock bound with the exact number of exit bonds. -/
theorem critical_free_square_link (g : ℝ) (hg : 0 ≤ g) (r : ℕ) :
    let K := tfimThermalCriticalCoupling g
    ∃ e : CriticalSquareExit r,
      1 / (4 * (2 * (r : ℝ) + 1) * K * Real.exp (2 * g)) ≤
        criticalBornCorrelation (2*r+1) .free K g
          (criticalBoxCenter r) (criticalExitInner r e) := by
  intro K
  have hK : 0 < K := tfim_thermalCriticalCoupling_pos hg
  have he := critical_exit_at_thermalThreshold_simon hg (tfim_thermalOrderedSet_nonempty g hg) r
  have hc : ((Finset.univ : Finset (CriticalSquareExit r)).card : ℝ) =
      4 * (2 * (r : ℝ) + 1) := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  obtain ⟨e, _, h⟩ := critical_exit_sum_has_large_edge Finset.univ
    (fun e => criticalBornCorrelation (2*r+1) .free K g
      (criticalBoxCenter r) (criticalExitInner r e))
    (mul_pos hK (Real.exp_pos (2 * g))) (by positivity) hc.le he
  refine ⟨e, ?_⟩
  rwa [mul_comm (K * Real.exp (2 * g)), ← mul_assoc] at h

/-- Free FK connectivity of the selected endpoint and the center at time
zero. A single positive constant works for all radii on fine enough meshes. -/
theorem critical_free_mesh_link (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r →
      ∃ y : Site (2*r+1), criticalBoxBoundary r y ∧
        ∀ᶠ M : ℕ in atTop, c ≤ (r : ℝ) *
          fkConnectionProb (fkTrotterSrc (M := M) (b := .free)) fkTrotterDst
            (fkTrotterCoupling K g) (criticalBoxCenter r, 0) (y, 0) := by
  intro K
  have hK : 0 < K := tfim_thermalCriticalCoupling_pos hg.le
  let c := 1 / (12 * K * Real.exp (2 * g))
  refine ⟨c, by unfold c; positivity, fun r hr => ?_⟩
  obtain ⟨e, he⟩ := critical_free_square_link g hg.le r
  let y := criticalExitInner r e
  refine ⟨y, criticalExitInner_on_boundary r e, ?_⟩
  have hlim : Tendsto (fun M : ℕ =>
      fkConnectionProb (fkTrotterSrc (M := M) (b := .free)) fkTrotterDst
        (fkTrotterCoupling K g) (criticalBoxCenter r, 0) (y, 0)) atTop
      (𝓝 (criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) y)) :=
    fkTrotterSameTimeConnection_tendsto _ .free K g hg (criticalBoxCenter r) y
  have hlt : c < (r : ℝ) * (1 / (4 * (2 * (r : ℝ) + 1) * K * Real.exp (2 * g))) := by
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    unfold c
    field_simp
    linarith
  exact ((hlim.const_mul (r : ℝ)).eventually_const_lt
    (hlt.trans_le (mul_le_mul_of_nonneg_left he (by positivity)))).mono fun _ h => h.le

end TFIMCKG
