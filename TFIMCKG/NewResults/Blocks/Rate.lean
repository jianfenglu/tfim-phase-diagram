module

public import TFIMCKG.NewResults.Blocks.Passage
public import TFIMCKG.NewResults.Blocks.Exchange
public import TFIMCKG.NewResults.Slab.Paint

/-!
# From conditional estimates to the physical rate

At the root, averaging the full configuration gives the smallest
quadratic error among constants. The inverse multiplier from the block
estimate is the rate, without a factor for the number of sites.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open Filter

variable {L M : ℕ} {b : Boundary} {K g C : ℝ}

/-- The unnormalized Ising weight, with one complete time grid per site. -/
def rodGridWeight (L : ℕ) (b : Boundary) (K g : ℝ) (M : ℕ) (z : Site L → SlabTrace M) :
    ℝ := fkSpinWeight (fkTrotterSrc (b := b)) fkTrotterDst (fkTrotterCoupling K g)
      (Function.uncurry z)

theorem rodGridWeight_pos (b : Boundary) (K g : ℝ) (z : Site L → SlabTrace M) :
    0 < rodGridWeight L b K g M z := Finset.prod_pos fun _ _ => Real.exp_pos _

theorem rodGridMean_eq (L : ℕ) (b : Boundary) (K g : ℝ) (M : ℕ)
    (f : SpinConfig (GraphFKVertex (Site L) M) → ℝ) :
    rodGridMean L b K g M f =
      (∑ z, rodGridWeight L b K g M z * f (Function.uncurry z)) /
        ∑ z, rodGridWeight L b K g M z := by
  let W := disorderedIsingWeight (graphFKSrc (spinSpatialSrc (L := L) (b := b)))
    (graphFKDst spinSpatialDst) (graphFKCoupling M (fun _ => K) g) (fun _ => 0)
  have he (z : Site L → SlabTrace M) : W (Function.uncurry z) = rodGridWeight L b K g M z := by
    simp only [W,disorderedIsingWeight,zero_mul,Finset.sum_const_zero,Real.exp_zero,mul_one]
    unfold rodGridWeight fkSpinWeight
    refine Finset.prod_congr rfl fun e _ => ?_
    cases e <;> rfl
  let e := Equiv.curry (Site L) (Fin (M+1)) Bool
  change disorderedLawMean (disorderedSpinNormalized W) f = _
  simp only [disorderedLawMean, disorderedSpinNormalized, div_mul_eq_mul_div,
    ← Finset.sum_div]
  congr 1
  · exact Fintype.sum_equiv e _ _ fun s => by change W s * f s = _; rw [← he]; rfl
  · exact Fintype.sum_equiv e _ _ fun s => he (e s)

theorem disorderedLawMean_variance_le {Ω : Type} [Fintype Ω] {q : Ω → ℝ}
    (hq : disorderedFiniteLaw q) (f : Ω → ℝ) (c : ℝ) :
    disorderedLawMean q (fun z => f z ^ 2) - (disorderedLawMean q f)^2 ≤
      disorderedLawMean q (fun z => (f z - c)^2) := by
  let m := disorderedLawMean q f
  have h : disorderedLawMean q (fun z => (f z - c)^2) =
      disorderedLawMean q (fun z => f z ^ 2) - 2*c*m + c^2 := by
    have he (z : Ω) : q z * (f z - c)^2 = q z * (f z)^2 - 2*c*(q z * f z) + c^2*q z := by
      ring
    simp only [m,disorderedLawMean,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,hq.2,mul_one]
  rw [h]
  dsimp only [m]
  linarith only [sq_nonneg (disorderedLawMean q f - c)]

theorem rodGridInequality_of_block (hC : 0 < C)
    (h : BlockPoincare (rodGridWeight L b K g M) Finset.univ C) :
    RodGridInequality L b K g C⁻¹ M := by
  intro f p hp
  let A := rodGridMean L b K g M
  let W := rodGridWeight L b K g M
  let Z := ∑ z, W z
  let F (z : Site L → SlabTrace M) := f (Function.uncurry z)
  let P (i : Site L) (z : Site L → SlabTrace M) := p i (Function.uncurry z)
  have hZ : 0 < Z := Finset.sum_pos (fun z _ => rodGridWeight_pos _ _ _ z)
    Finset.univ_nonempty
  obtain ⟨c,hc⟩ := h F P (fun i x y hxy => hp i _ _ (fun j hj t => congrFun (hxy j hj) t))
    (fun _ _ => false)
  simp only [Finset.piecewise_univ] at hc
  have hv : A (fun z => f z ^ 2) - (A f)^2 ≤ A (fun z => (f z-c)^2) := by
    exact disorderedLawMean_variance_le (disorderedSpinNormalized_law _
      (disorderedIsingWeight_pos _ _ _ _)) f c
  refine (mul_le_mul_of_nonneg_left hv (inv_pos.mpr hC).le).trans ?_
  simp only [A,rodGridMean_eq,← Finset.sum_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((inv_mul_le_iff₀ hC).mpr ?_) hZ.le
  refine hc.trans_eq ?_
  simp only [blockError,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Block estimates may start at a volume-dependent resolution. -/
theorem inv_le_rodHeatBathGap_of_block (hL : 0 < L) (hg : 0 < g) (hC : 0 < C)
    (h : ∃ᶠ n in atTop, BlockPoincare
      (rodGridWeight L b K g (rodGridIndex n)) Finset.univ C) :
    C⁻¹ ≤ rodHeatBathGap L b K g hL hg :=
  le_rodHeatBathGap_of_grid b K hL hg
    (h.mono fun _ hn => rodGridInequality_of_block hC hn)

end TFIMCKG
