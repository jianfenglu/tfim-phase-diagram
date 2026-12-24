module
public import TFIMCKG.CriticalDissipativeTFIMTail

/-! Radial shell costs multiply the actual distant-center weight.
Charge the shell radius before summing centers outside the reference
ball, not after taking a volume-dependent supremum. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem criticalTFIMRadiusShellMass_uniform (C a μ : ℝ)
    (hC : 0≤C) (hμ : μ<a) :
    ∃ B : ℝ,0≤B ∧ ∀ N : ℕ,
      (∑ r : Fin N, (C*Real.exp (-a*(r.val:ℝ)))*((2*(r.val:ℝ)+3)^2)*
        Real.exp (μ*((r.val:ℝ)+1)))≤B := by
  let F (r : ℕ) := (C*Real.exp μ)*((2*(r:ℝ)+3)^2)*Real.exp (-(a-μ)*(r:ℝ))
  have hf (r : ℕ) : 0≤F r := by
    dsimp [F]
    positivity
  have hS : Summable F := by
    have ha : 0<a-μ := sub_pos.mpr hμ
    have h' := ((((Real.summable_pow_mul_exp_neg_nat_mul 2 ha).mul_left 4).add
      ((Real.summable_pow_mul_exp_neg_nat_mul 1 ha).mul_left 12)).add
      ((Real.summable_pow_mul_exp_neg_nat_mul 0 ha).mul_left 9)).mul_left (C*Real.exp μ)
    exact h'.congr (fun r=>by dsimp [F]; ring)
  refine ⟨∑' r,F r,tsum_nonneg hf,?_⟩
  intro N
  calc
    _ = ∑ r : Fin N,F r.val := by
      apply Finset.sum_congr rfl
      intro r _
      dsimp only [F]
      rw [show μ*((r.val:ℝ)+1)=μ+μ*(r.val:ℝ) by ring,Real.exp_add,
        show -(a-μ)*(r.val:ℝ)=-a*(r.val:ℝ)+μ*(r.val:ℝ) by ring,Real.exp_add]
      ring
    _ = ∑ r∈Finset.range N,F r := Fin.sum_univ_eq_sum_range F N
    _ ≤ _ := hS.sum_le_tsum _ (fun r _=>hf r)

theorem criticalDissipativeWeight_antitone {V : Type*} (r : V→ℝ)
    (hr : ∀ x,0≤r x) (X : Finset V) {u v : ℝ} (h : u≤v) :
    criticalDissipativeWeight r v X≤criticalDissipativeWeight r u X := by
  unfold criticalDissipativeWeight
  apply Finset.sum_le_sum
  intro x _
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (hr x)

end TFIMCKG
