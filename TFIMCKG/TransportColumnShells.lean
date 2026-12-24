module
public import TFIMCKG.SpinBallGrowth
public import TFIMCKG.SpinTensorSplit
public import Mathlib.Analysis.PSeries

/-! Uniform summation of scalar exterior-tester errors on either square
lattice. The small inverse polynomial required by the product
number bound is recovered from any sufficiently summable reverse LR tail. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators

/-- A volume-independent weighted exterior-shell estimate. No limiting
infinite lattice is substituted for the actual finite graph distance. -/
theorem spinGraph_weighted_tail_uniform (p : ℕ) (f : ℕ→ℝ) (h₀ : ∀k,0≤f k)
    (hs : Summable (fun k : ℕ=>(2*(k:ℝ)+3)^2*(1+(k:ℝ))^p*f k)) :
    ∃ C : ℝ, 0≤C ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L) (r : ℕ),
      (1+(r:ℝ))^p*(∑ y : SpinOutside (spinLightConeBall b x r), f ((tfimCutGraph L b).dist x y.1))≤C := by
  classical
  let F (k : ℕ) := (2*(k:ℝ)+3)^2*(1+(k:ℝ))^p*f k
  have hF (k) : 0≤F k := by dsimp only [F]; positivity [h₀ k]
  refine ⟨∑'k,F k,tsum_nonneg hF,?_⟩
  intro L b x r
  let S := spinLightConeBall b x r
  let d := fun y : SpinOutside S=>(tfimCutGraph L b).dist x y.1
  let I := Finset.univ.image d
  have hm : ∀i∈Finset.univ,d i∈I := fun i hi=>Finset.mem_image.mpr ⟨i,hi,rfl⟩
  have hge (y : SpinOutside S) : r≤d y :=
    Nat.le_of_not_gt (fun h=>y.2 ((mem_spinLightConeBall_iff_dist b x y.1 r).mpr h))
  change _*(∑y,f (d y))≤_
  rw [Finset.mul_sum,←Finset.sum_fiberwise_of_maps_to hm]
  apply le_trans _ (hs.sum_le_tsum I (fun k _=>hF k))
  apply Finset.sum_le_sum; intro k hk
  let B := Finset.univ.filter (fun y : SpinOutside S=>d y=k)
  have hsub : B.image Subtype.val⊆spinLightConeBall b x (k+1) := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact (mem_spinLightConeBall_iff_dist b x v.1 (k+1)).mpr ((Finset.mem_filter.mp hv).2.trans_lt (Nat.lt_succ_self _))
  have hcard : B.card≤(2*(k+1)+1)^2 := by
    rw [← Finset.card_image_of_injective B Subtype.val_injective]
    exact (Finset.card_le_card hsub).trans (card_spinLightConeBall_le_square b x (k+1))
  calc
    _ ≤ ∑_y∈B,(1+(k:ℝ))^p*f k := by
      apply Finset.sum_le_sum; intro y hy
      have hd := (Finset.mem_filter.mp hy).2
      have hr : (r:ℝ)≤(k:ℝ) := by exact_mod_cast (hge y).trans_eq hd
      rw [hd]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0≤1+(r:ℝ) by positivity) (by linarith : 1+(r:ℝ)≤1+(k:ℝ)) p) (h₀ k)
    _ = (B.card:ℝ)*((1+(k:ℝ))^p*f k) := by simp
    _ ≤ ((2*(k+1)+1:ℕ)^2:ℝ)*((1+(k:ℝ))^p*f k) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by positivity) (h₀ k))
    _ = F k := by dsimp only [F];push_cast;ring

/-- In d=2 an eighth-order reverse tail already pays both shell counting
and the fourth-order localization needed by the thin-shell number bound. -/
theorem spinGraph_pow8_exterior_tail :
    ∃ C : ℝ, 0≤C ∧ ∀(L : ℕ) (b : Boundary) (x : Site L) (r : ℕ),
      (1+(r:ℝ))^4*(∑y : SpinOutside (spinLightConeBall b x r),
        1/(1+(((tfimCutGraph L b).dist x y.1):ℝ))^8)≤C := by
  apply spinGraph_weighted_tail_uniform 4 (fun k : ℕ=>1/(1+(k:ℝ))^8) (fun _=>by positivity)
  have hs : Summable (fun k : ℕ=>1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  have h' : Summable (fun k : ℕ=>9*(1/(1+(k:ℝ))^2)) :=
    (((summable_nat_add_iff 1).mpr hs).mul_left 9).congr (fun k=>by push_cast;rw [add_comm (k:ℝ) 1])
  refine h'.of_nonneg_of_le (fun k=>by positivity) ?_
  intro k
  have hu : 0<(1+(k:ℝ)) := by positivity
  have hp : (2*(k:ℝ)+3)^2≤(3*(1+(k:ℝ)))^2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α:=ℝ) k]) 2
  calc
    _ ≤ (3*(1+(k:ℝ)))^2*(1+(k:ℝ))^4*(1/(1+(k:ℝ))^8) := by gcongr
    _ = _ := by field_simp; ring

end TFIMCKG
