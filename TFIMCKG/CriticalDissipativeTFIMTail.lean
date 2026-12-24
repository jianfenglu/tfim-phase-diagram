module
public import TFIMCKG.CriticalDissipativeTFIMRow
public import TFIMCKG.CriticalDissipativeShellWeights

/-! Center restriction is paid by an actual uniform exponential tail
on either physical boundary. Both the active and inactive sums are
charged by distance; simply multiplying by the ambient cardinality
would destroy the critical rate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem criticalTFIMCenterTail_uniform (m : ℝ) (hm : 0<m) :
    ∃ C : ℝ,0≤C ∧ ∀ (L : ℕ) (b : Boundary) (y : Site L)
      (R : ℝ) (S : Finset (Site L))
      (_hS : ∀x∈S,R≤((tfimCutGraph L b).dist x y:ℝ)),
      (∑ x∈S,Real.exp (-m*((tfimCutGraph L b).dist x y:ℝ)))≤
        C*Real.exp (-m/2*R) := by
  obtain ⟨C,hC,hSum⟩ := spinGraph_exp_sum_uniform (m/2) (by linarith)
  refine ⟨C,hC,?_⟩
  intro L b y R S hS
  let d (x : Site L) := ((tfimCutGraph L b).dist x y:ℝ)
  have hSum' : (∑ x,Real.exp (-m/2*d x))≤C := by
    apply le_trans _ (hSum L b y)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro x _
    change Real.exp (-m/2*((tfimCutGraph L b).dist x y:ℝ))=_
    rw [show (tfimCutGraph L b).dist x y=(tfimCutGraph L b).dist y x from SimpleGraph.dist_comm,
      neg_div]
  calc
    _ ≤ ∑ x∈S,Real.exp (-m/2*R)*Real.exp (-m/2*d x) := by
      apply Finset.sum_le_sum
      intro x hx
      change Real.exp (-m*d x)≤_
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      exact by nlinarith only [hS x hx,hm, mul_nonneg hm.le (sub_nonneg.mpr (hS x hx))]
    _ = Real.exp (-m/2*R)*(∑ x∈S,Real.exp (-m/2*d x)) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (-m/2*R)*(∑ x,Real.exp (-m/2*d x)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun x _ _=>Real.exp_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hSum' (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

theorem criticalTFIMCenterSplit_distances {L : ℕ} (b : Boundary) (x y : Site L)
    (z : Site L) (h : ((tfimCutGraph L b).dist y z:ℝ)≤
      ((tfimCutGraph L b).dist x y:ℝ)/3) :
    (2/3:ℝ)*((tfimCutGraph L b).dist x y:ℝ)≤((tfimCutGraph L b).dist z x:ℝ) := by
  have hd :
      ((tfimCutGraph L b).dist x y:ℝ)≤
        ((tfimCutGraph L b).dist x z:ℝ)+((tfimCutGraph L b).dist z y:ℝ) := by
    exact_mod_cast (tfimCutGraph_reachable b x z).dist_triangle_left y
  rw [show (tfimCutGraph L b).dist x z=(tfimCutGraph L b).dist z x from SimpleGraph.dist_comm,
    show (tfimCutGraph L b).dist z y=(tfimCutGraph L b).dist y z from SimpleGraph.dist_comm] at hd
  linarith

theorem criticalTFIMBallWeight_center_le {L : ℕ} (b : Boundary) (x y : Site L)
    (r : ℕ) (μ : ℝ) (hμ : 0≤μ) :
    criticalDissipativeWeight (fun z=>((tfimCutGraph L b).dist z y:ℝ)) μ
      (spinLightConeBall b x (r+1))≤
      ((2*(r:ℝ)+3)^2)*Real.exp (μ*((r:ℝ)+1))*Real.exp (-μ*((tfimCutGraph L b).dist x y:ℝ)) := by
  let d (z : Site L) := ((tfimCutGraph L b).dist z y:ℝ)
  have he (z : Site L) (hz : z∈spinLightConeBall b x (r+1)) :
      Real.exp (-μ*d z)≤Real.exp (μ*((r:ℝ)+1))*Real.exp (-μ*d x) := by
    have hs := (mem_spinLightConeBall_iff_dist b x z (r+1)).mp hz
    have hs' : ((tfimCutGraph L b).dist x z:ℝ)≤(r:ℝ)+1 := by exact_mod_cast hs.le
    have hd : d x≤((tfimCutGraph L b).dist x z:ℝ)+d z := by
      dsimp only [d]
      exact_mod_cast (tfimCutGraph_reachable b x z).dist_triangle_left y
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh : d x-d z≤(r:ℝ)+1 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hh hμ]
  unfold criticalDissipativeWeight
  calc
    _ ≤ ∑ z∈spinLightConeBall b x (r+1),Real.exp (μ*((r:ℝ)+1))*Real.exp (-μ*d x) :=
      Finset.sum_le_sum fun z hz=>he z hz
    _ ≤ ((2*(r:ℝ)+3)^2)*(Real.exp (μ*((r:ℝ)+1))*Real.exp (-μ*d x)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_spinLightConeBall_le_square b x (r+1)
    _ = _ := by ring

end TFIMCKG
