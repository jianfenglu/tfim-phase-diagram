module
public import TFIMCKG.DisorderedPathColumnLaw
public import TFIMCKG.DisorderedGridReconstructionBalance
/-! Reconstruction gives a uniform O(1/M) error for tests of the actual
whole fine path, at any fixed field profile with at most four neighbors. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {m n : ℕ} [NeZero m]
local notation "Fine" => (Fin (m*(n+1))→Bool)

def disorderedColumnReadout (δ : ℝ) (F : Fine→ℝ) (σ : Fin m→Bool) : ℝ :=
  ∑ w : Fin m→Fin n→Bool,disorderedStructuredReference m n δ σ w*F (disorderedPathChart σ w)

theorem disorderedColumnReadout_abs (δ : ℝ) (hδ : 0<δ) (F : Fine→ℝ) (hF : ∀ v,|F v|≤1)
    (σ : Fin m→Bool) : |disorderedColumnReadout δ F σ|≤1 := by
  unfold disorderedColumnReadout
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ w : Fin m→Fin n→Bool,disorderedStructuredReference m n δ σ w := by
      apply Finset.sum_le_sum
      intro w _
      have hw : 0≤disorderedStructuredReference m n δ σ w :=
        Finset.prod_nonneg (fun j _=>disorderedBridgeEndpointLaw_nonneg δ hδ n _ _ _)
      rw [abs_mul,abs_of_nonneg hw]
      exact (mul_le_mul_of_nonneg_left (hF _) hw).trans_eq (mul_one _)
    _ = _ := by
      unfold disorderedStructuredReference
      have h := disordered_finiteProduct_sum
        (fun (j:Fin m) (w:Fin n→Bool)=>disorderedBridgeEndpointLaw δ n (σ j) (σ (j+1)) w)
      exact h.trans (by simp [disorderedBridgeEndpointLaw_sum δ hδ])

theorem disorderedColumnBridgeVariation_le (δ : ℝ) (hδ : 0<δ)
    (a : Fin (m*(n+1))→ℝ) (K : ℝ) (hK : 0≤K)
    (ha : ∀ i,|a i|≤4*K/((m:ℝ)*(n+1))) (σ : Fin m→Bool) :
    (∑ w,|disorderedStructuredTiltedBridges m n δ σ (disorderedTimeInteriorField a) w-
      disorderedStructuredReference m n δ σ w|) ≤
      (m:ℝ)*((1+Real.exp (8*K))*(((n:ℝ)+1)*δ)^2) +
      ((Real.exp (8*K)-1)/m)*disorderedCyclicFlip σ := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
  have hmp : 0 < (m:ℝ) := by linarith
  apply (disorderedStructuredBridgeVariation m n δ hδ σ (disorderedTimeInteriorField a) (4*K/m)
    (by positivity) (disorderedTimeInteriorField_bound a K hK ha)).trans
  unfold disorderedCyclicFlip
  rw [Finset.mul_sum,←show (∑ _ : Fin m,(1+Real.exp (8*K))*(((n:ℝ)+1)*δ)^2)=
    (m:ℝ)*((1+Real.exp (8*K))*(((n:ℝ)+1)*δ)^2) by simp,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [show 2*(4*K/(m:ℝ))=8*K/m by ring]
  by_cases h : σ j=σ (j+1)
  · simp [h]
    have hE : Real.exp (8*K/m) ≤ Real.exp (8*K) :=
      Real.exp_le_exp.mpr ((div_le_iff₀ hmp).mpr (by nlinarith))
    gcongr
  · simp only [h,ne_eq,not_false_eq_true,ite_true,ite_false,mul_one]
    exact (disordered_exp_div_sub_le (8*K) m hm).trans (le_add_of_nonneg_left (by positivity))

def disorderedColumnReconstructionConstant (K g : ℝ) : ℝ :=
  (1+Real.exp (8*K))*g^2 + (Real.exp (8*K)-1)*Real.exp (8*K)*(g*Real.tanh g)

theorem disorderedColumnReconstruction (δ : ℝ) (hδ : 0<δ)
    (a : Fin (m*(n+1))→ℝ) (K : ℝ) (hK : 0≤K)
    (ha : ∀ i,|a i|≤4*K/((m:ℝ)*(n+1))) (F : Fine→ℝ) (hF : ∀ v,|F v|≤1) :
    |disorderedLawMean (disorderedColumnLaw δ a) F -
      disorderedLawMean (disorderedFiniteMarginal (disorderedColumnLaw δ a) disorderedColumnGrid)
        (disorderedColumnReadout δ F)| ≤
      disorderedColumnReconstructionConstant K ((m:ℝ)*(n+1)*δ)/m := by
  let Q := disorderedFiniteMarginal (disorderedColumnLaw δ a) disorderedColumnGrid
  let A := (1+Real.exp (8*K))*(((n:ℝ)+1)*δ)^2
  let B := (Real.exp (8*K)-1)/(m:ℝ)
  have hM : 0 < (m:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
  have hQ (σ) : 0≤Q σ := Finset.sum_nonneg (fun v _=>by
    split
    · exact (disorderedColumnLaw_law δ hδ a).1 v
    · rfl)
  have hQ1 : ∑ σ,Q σ=1 := by
    have h := disorderedLawMean_marginal (disorderedColumnLaw δ a) disorderedColumnGrid (fun _=>1)
    simpa [disorderedLawMean,Function.comp] using h.trans (by
      simp [disorderedLawMean,(disorderedColumnLaw_law δ hδ a).2])
  have hB : 0≤B := div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))) hM.le
  have hFlip : disorderedLawMean Q disorderedCyclicFlip ≤
      Real.exp (8*K)*(((m:ℝ)*(n+1)*δ)*Real.tanh ((m:ℝ)*(n+1)*δ)) := by
    dsimp [Q]
    rw [disorderedLawMean_marginal]
    apply le_trans _ (disorderedColumnLaw_flip_mean δ hδ.le a K ha)
    rw [disorderedColumnLaw_sum_chart,disorderedColumnLaw_sum_chart]
    apply Finset.sum_le_sum
    intro σ _
    apply Finset.sum_le_sum
    intro w _
    rw [Function.comp_apply,disorderedColumnGrid_chart]
    exact mul_le_mul_of_nonneg_left (disorderedPathChart_flip_bound σ w)
      ((disorderedColumnLaw_law δ hδ a).1 _)
  have hPoint (σ : Fin m→Bool) :
      |∑ w : Fin m→Fin n→Bool,
       (disorderedStructuredTiltedBridges m n δ σ (disorderedTimeInteriorField a) w-
         disorderedStructuredReference m n δ σ w)*F (disorderedPathChart σ w)| ≤
        (m:ℝ)*A+B*disorderedCyclicFlip σ := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (disorderedColumnBridgeVariation_le δ hδ a K hK ha σ)
    apply Finset.sum_le_sum
    intro w _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hF _) (abs_nonneg _)).trans_eq (mul_one _)
  have hExpand :
      disorderedLawMean (disorderedColumnLaw δ a) F -
      disorderedLawMean Q (disorderedColumnReadout δ F) =
      ∑ σ : Fin m→Bool,Q σ*(∑ w : Fin m→Fin n→Bool,
        (disorderedStructuredTiltedBridges m n δ σ (disorderedTimeInteriorField a) w-
         disorderedStructuredReference m n δ σ w)*F (disorderedPathChart σ w)) := by
    rw [disorderedColumnLaw_sum_chart]
    unfold disorderedLawMean disorderedColumnReadout
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    simp_rw [Finset.mul_sum,←Finset.sum_sub_distrib,disorderedColumnPath_eq_grid_times_bridge δ hδ]
    apply Finset.sum_congr rfl
    intro w _
    dsimp [Q]
    ring
  rw [hExpand]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let H (σ : Fin m→Bool) := ∑ w : Fin m→Fin n→Bool,
    (disorderedStructuredTiltedBridges m n δ σ (disorderedTimeInteriorField a) w -
      disorderedStructuredReference m n δ σ w) * F (disorderedPathChart σ w)
  change (∑ σ,|Q σ * H σ|)≤_
  have hMid : (∑ σ,|Q σ*H σ|) ≤ ∑ σ,Q σ*((m:ℝ)*A+B*disorderedCyclicFlip σ) := by
    apply Finset.sum_le_sum
    intro σ _
    rw [abs_mul,abs_of_nonneg (hQ σ)]
    exact mul_le_mul_of_nonneg_left (hPoint σ) (hQ σ)
  apply hMid.trans
  have hSum : (∑ σ,Q σ*((m:ℝ)*A+B*disorderedCyclicFlip σ)) =
      (m:ℝ)*A+B*disorderedLawMean Q disorderedCyclicFlip := by
    simp_rw [mul_add,Finset.sum_add_distrib]
    rw [←Finset.sum_mul,hQ1,one_mul]
    unfold disorderedLawMean
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    ring
  rw [hSum]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFlip hB)).trans
  apply le_of_eq
  dsimp [A,B,disorderedColumnReconstructionConstant]
  field_simp

end TFIMCKG
