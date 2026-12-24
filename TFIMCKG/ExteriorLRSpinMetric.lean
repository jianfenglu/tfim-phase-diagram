module
public import TFIMCKG.ExteriorLRConvolution
public import TFIMCKG.SpinBallGrowth
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.FieldSimp

/-! The actual open or periodic square TFIM metric supplies the uniform
polynomial mass required by the abstract convolution theorem. No shell
interaction or real-time dynamics estimate is asserted here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators

theorem exterior_tfim_lr_polynomial_mass :
    ∃ P : ℝ,0≤P ∧ ∀(L : ℕ) (b : Boundary) (u : Site L),
      (∑ v : Site L,exteriorLRPoly ((tfimCutGraph L b).dist u v:ℝ))≤P := by
  let h (j : ℕ) := 9*(1/((j:ℝ)+1)^2)
  have hsum₀ : Summable (fun j : ℕ=>1/(j:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsum : Summable h := by
    apply (((summable_nat_add_iff 1).mpr hsum₀).mul_left 9).congr
    intro j
    simp only [h,Nat.cast_add,Nat.cast_one]
  have h₀ (j : ℕ) : 0≤h j := by unfold h; positivity
  refine ⟨∑'j,h j,tsum_nonneg h₀,?_⟩
  intro L b u
  let d := (tfimCutGraph L b).dist u
  let I := Finset.univ.image d
  have hm : ∀i∈Finset.univ,d i∈I := fun i hi=>Finset.mem_image.mpr ⟨i,hi,rfl⟩
  rw [←Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ j∈I,h j := by
      apply Finset.sum_le_sum
      intro j _
      let F := Finset.univ.filter (fun v : Site L=>d v=j)
      have hc : F.card≤(2*(j+1)+1)^2 := by
        apply (Finset.card_le_card _).trans (card_spinLightConeBall_le_square b u (j+1))
        intro v hv
        apply (mem_spinLightConeBall_iff_dist b u v _).mpr
        change v∈Finset.univ.filter (fun v : Site L=>d v=j) at hv
        exact (Finset.mem_filter.mp hv).2.trans_lt (Nat.lt_succ_self _)
      have hcard : (F.card:ℝ)≤(2*((j:ℝ)+1)+1)^2 := by exact_mod_cast hc
      have hnum : (2*((j:ℝ)+1)+1)^2≤9*((j:ℝ)+1)^2 := by
        have hpos := Nat.cast_nonneg (α:=ℝ) j
        have hle : 2*((j:ℝ)+1)+1≤3*((j:ℝ)+1) := by linarith only [hpos]
        simpa only [mul_pow,show (3:ℝ)^2=9 by norm_num] using
          pow_le_pow_left₀ (by positivity : 0≤2*((j:ℝ)+1)+1) hle 2
      calc
        _ = ∑ _v∈F,exteriorLRPoly (j:ℝ) := by
          apply Finset.sum_congr rfl
          intro v hv
          change v∈Finset.univ.filter (fun v : Site L=>d v=j) at hv
          change exteriorLRPoly (d v:ℝ)=_
          rw [(Finset.mem_filter.mp hv).2]
        _ = (F.card:ℝ)*exteriorLRPoly (j:ℝ) := by
          rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ (9*((j:ℝ)+1)^2)*exteriorLRPoly (j:ℝ) :=
          mul_le_mul_of_nonneg_right (hcard.trans hnum) (exterior_lr_poly_nonneg _ (Nat.cast_nonneg _))
        _ = h j := by
          unfold exteriorLRPoly h
          have hj : (j:ℝ)+1≠0 := by positivity
          rw [show (1:ℝ)+(j:ℝ)=(j:ℝ)+1 from add_comm ..]
          field_simp [hj] <;> ring
    _ ≤ _ := hsum.sum_le_tsum I (fun j _=>h₀ j)

theorem exterior_tfim_lr_weight_convolution :
    ∃ P : ℝ,0≤P ∧ ∀(L : ℕ) (b : Boundary) (a : ℝ),0≤a→
      ∀u v : Site L,
      (∑ z : Site L,exteriorLRWeight a ((tfimCutGraph L b).dist u z:ℝ)*
        exteriorLRWeight a ((tfimCutGraph L b).dist z v:ℝ))≤
        (32*P)*exteriorLRWeight a ((tfimCutGraph L b).dist u v:ℝ) := by
  obtain ⟨P,hP,hMass⟩ := exterior_tfim_lr_polynomial_mass
  refine ⟨P,hP,?_⟩
  intro L b a ha u v
  apply exterior_lr_weight_convolution
    (fun u v : Site L=>((tfimCutGraph L b).dist u v:ℝ)) a P ha
  · exact fun _ _=>Nat.cast_nonneg _
  · intro x y
    exact_mod_cast (tfimCutGraph L b).dist_comm (u:=x) (v:=y)
  · intro x y z
    exact_mod_cast (tfimCutGraph_reachable b x z).dist_triangle_left y
  · exact hMass L b

end TFIMCKG
