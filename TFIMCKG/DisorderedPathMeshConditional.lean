module
public import TFIMCKG.DisorderedPathMeshChart
public import TFIMCKG.DisorderedPathBridgeProduct
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-! Exact physical signed-field decomposition on fine cyclic time columns.
The law conditioned on all sampled spins is the product of the tilted
open bridges with the sampled endpoint field factored out. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix Classical

variable {m n : ℕ} [NeZero m]

private local instance : NeZero (m*(n+1)) := ⟨Nat.mul_ne_zero (NeZero.ne _) (Nat.succ_ne_zero _)⟩

def disorderedTimeFineField (a : Fin (m*(n+1))→ℝ) (v : Fin (m*(n+1))→Bool) : ℝ :=
  ∑ i,a i * spin (v i)

def disorderedTimeInteriorField (a : Fin (m*(n+1))→ℝ) (j : Fin m) (w : Fin n→Bool) : ℝ :=
  ∑ k,a (disorderedTimeIndex j k.succ) * spin (w k)

def disorderedTimeGridField (a : Fin (m*(n+1))→ℝ) (σ : Fin m→Bool) : ℝ :=
  ∑ j,a (disorderedTimeIndex j 0) * spin (σ j)

theorem disorderedTimeFineField_split (a : Fin (m*(n+1))→ℝ) (σ : Fin m→Bool)
    (w : Fin m→Fin n→Bool) :
    disorderedTimeFineField a (disorderedPathChart σ w) =
      disorderedTimeGridField a σ + ∑ j,disorderedTimeInteriorField a j (w j) := by
  unfold disorderedTimeFineField disorderedTimeGridField disorderedTimeInteriorField
  rw [←Fintype.sum_equiv (finProdFinEquiv : Fin m × Fin (n+1) ≃ _) _
    (fun i=>a i * spin (disorderedPathChart σ w i)) (fun p=>rfl)]
  rw [Fintype.sum_prod_type,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_succ]
  change a (disorderedTimeIndex j 0)*spin (disorderedPathChart σ w (disorderedTimeIndex j 0))+
    (∑ k : Fin n,a (disorderedTimeIndex j k.succ)*
      spin (disorderedPathChart σ w (disorderedTimeIndex j k.succ))) = _
  simp only [disorderedPathChart_index,Fin.cons_zero,Fin.cons_succ]

def disorderedColumnTiltedWeight (δ : ℝ) (a : Fin (m*(n+1))→ℝ)
    (v : Fin (m*(n+1))→Bool) : ℝ :=
  (∏ i,disorderedSingleSpinTransfer δ (v i) (v (i+1))) *
    Real.exp (disorderedTimeFineField a v)

theorem disorderedColumnTiltedWeight_split (δ : ℝ) (a : Fin (m*(n+1))→ℝ)
    (σ : Fin m→Bool) (w : Fin m→Fin n→Bool) :
    disorderedColumnTiltedWeight δ a (disorderedPathChart σ w) =
      Real.exp (disorderedTimeGridField a σ) *
        disorderedStructuredConditional m n δ σ (disorderedTimeInteriorField a) w := by
  rw [disorderedColumnTiltedWeight,disorderedPathChart_product,disorderedTimeFineField_split,
    Real.exp_add,Real.exp_sum]
  unfold disorderedStructuredConditional disorderedBridgeWeight
  rw [Finset.prod_mul_distrib]
  ring

theorem disorderedColumnTiltedWeight_conditional (δ : ℝ) (hδ : 0<δ) (a : Fin (m*(n+1))→ℝ)
    (σ : Fin m→Bool) (w : Fin m→Fin n→Bool) :
    disorderedColumnTiltedWeight δ a (disorderedPathChart σ w) /
      (∑ (z : Fin m→Fin n→Bool),disorderedColumnTiltedWeight δ a (disorderedPathChart σ z)) =
      disorderedStructuredTiltedBridges m n δ σ (disorderedTimeInteriorField a) w := by
  simp_rw [disorderedColumnTiltedWeight_split,←Finset.mul_sum]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne',disorderedStructuredConditional_eq_product _ _ _ hδ]

theorem disorderedTimeInteriorField_bound (a : Fin (m*(n+1))→ℝ) (K : ℝ) (hK : 0≤K)
    (ha : ∀ i,|a i|≤4*K/((m:ℝ)*(n+1))) (j : Fin m) (w : Fin n→Bool) :
    |disorderedTimeInteriorField a j w|≤4*K/m := by
  unfold disorderedTimeInteriorField
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin n,4*K/((m:ℝ)*(n+1)) := by
      apply Finset.sum_le_sum
      intro k _
      have hs : |spin (w k)|=1 := by cases w k <;> norm_num [spin]
      simpa [abs_mul,hs] using ha (disorderedTimeIndex j k.succ)
    _ = (n:ℝ)*(4*K/((m:ℝ)*(n+1))) := by simp
    _ ≤ 4*K/m := by
      have hmp : 0<(m:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
      have hnp : 0<(n:ℝ)+1 := by positivity
      rw [show (n:ℝ)*(4*K/((m:ℝ)*(n+1)))=(4*K/m)*((n:ℝ)/(n+1)) by
        field_simp]
      calc
        _ ≤ (4*K/m)*1 := mul_le_mul_of_nonneg_left
          ((div_le_one hnp).mpr (by linarith)) (by positivity)
        _ = _ := mul_one _

theorem disorderedTimeFineField_bound (a : Fin (m*(n+1))→ℝ) (K : ℝ)
    (ha : ∀ i,|a i|≤4*K/((m:ℝ)*(n+1))) (v : Fin (m*(n+1))→Bool) :
    |disorderedTimeFineField a v|≤4*K := by
  unfold disorderedTimeFineField
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (m*(n+1)),4*K/((m:ℝ)*(n+1)) := by
      apply Finset.sum_le_sum
      intro i _
      have hs : |spin (v i)|=1 := by cases v i <;> norm_num [spin]
      simpa [abs_mul,hs] using ha i
    _ = _ := by
      have hm : (m:ℝ) ≠0 := by exact_mod_cast (NeZero.ne m)
      simp [Nat.cast_mul,Nat.cast_add]
      field_simp
end TFIMCKG
