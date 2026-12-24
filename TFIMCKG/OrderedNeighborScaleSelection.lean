module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Exact dependency order in Section 3.6. A0 and the static
constants are selected first; r is fixed before the comparison
block b, and then b is taken beyond all finite fit requirements. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology

def orderedNeighborResidual (C m : ℝ) (r : ℕ) : ℝ :=
  16*C/(m*(r:ℝ)^3)

def orderedNeighborFixedRBudget (U cr m D : ℝ) (b : ℕ) : ℝ :=
    U/(6*(b:ℝ))^3+2*Real.exp (-cr*(b:ℝ)^2)+
      4*Real.exp (-m^2*(b:ℝ)^2/(32*D))

theorem orderedNeighbor_invCube_tendsto (a : ℝ) (ha : 0<a) :
    Tendsto (fun n : ℕ => ((a*(n:ℝ))^3)⁻¹) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun n : ℕ => a*(n:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ha).mpr hN
  exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (3:ℕ)≠0)).comp hA)

theorem orderedNeighbor_expSquare_tendsto (c : ℝ) (hc : 0<c) :
    Tendsto (fun b : ℕ => Real.exp (-c*(b:ℝ)^2)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSQ : Tendsto (fun b : ℕ => (b:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp hN
  exact Real.tendsto_exp_atBot.comp (hSQ.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))

theorem orderedNeighbor_choose_r (C m ε : ℝ) (hm : 0<m) (hε : 0<ε) (rMin : ℕ) :
    ∃ r≥max 1 rMin,orderedNeighborResidual C m r<ε/3 := by
  have h0 := (orderedNeighbor_invCube_tendsto 1 (by norm_num)).const_mul (16*C/m)
  have hT : Tendsto (orderedNeighborResidual C m) atTop (𝓝 0) := by
    convert h0 using 1
    · funext n
      unfold orderedNeighborResidual
      rw [one_mul]
      ring
    · ring
  have hSmall : ∀ᶠ r : ℕ in atTop,orderedNeighborResidual C m r<ε/3 :=
    (tendsto_order.mp hT).2 _ (by positivity)
  obtain ⟨r,hr,hR⟩ := ((eventually_ge_atTop (max 1 rMin)).and hSmall).exists
  exact ⟨r,hr,hR⟩

theorem orderedNeighbor_fixedR_tendsto (U cr m D : ℝ) (hc : 0<cr) (hm : 0<m) (hD : 0<D) :
    Tendsto (orderedNeighborFixedRBudget U cr m D) atTop (𝓝 0) := by
  have hu := (orderedNeighbor_invCube_tendsto 6 (by norm_num)).const_mul U
  have hv := (orderedNeighbor_expSquare_tendsto cr hc).const_mul (2:ℝ)
  have hz := (orderedNeighbor_expSquare_tendsto (m^2/(32*D)) (by positivity)).const_mul (4:ℝ)
  convert (hu.add hv).add hz using 1
  · funext n
    unfold orderedNeighborFixedRBudget
    simp only [div_eq_mul_inv,Function.comp_apply]
    congr 2 <;> ring
  · ring

theorem orderedNeighbor_calibrate (C U m ε : ℝ) (hm : 0<m) (hε : 0<ε)
    (rMin : ℕ) (Rfit : ℕ→ℕ) (cr D : ℕ→ℝ) (hcr : ∀ r,0<cr r) (hD : ∀ r,0<D r) :
    ∃ r≥max 1 rMin, orderedNeighborResidual C m r<ε/3 ∧
      ∃ b₀≥max (max 1 r) (Rfit r), ∀ b≥b₀,
        orderedNeighborResidual C m r+orderedNeighborFixedRBudget U (cr r) m (D r) b≤ε := by
  obtain ⟨r,hr,hRes⟩ := orderedNeighbor_choose_r C m ε hm hε rMin
  have hEventually : ∀ᶠ b : ℕ in atTop,orderedNeighborFixedRBudget U (cr r) m (D r) b<2*ε/3 :=
    (tendsto_order.mp (orderedNeighbor_fixedR_tendsto U (cr r) m (D r) (hcr r) hm (hD r))).2 _ (by positivity)
  rcases eventually_atTop.mp hEventually with ⟨B,hB⟩
  let b₀ := max B (max (max 1 r) (Rfit r))
  refine ⟨r,hr,hRes,b₀,le_max_right _ _,?_⟩
  intro b hb
  have hh := hB b ((le_max_left _ _).trans hb)
  linarith

end TFIMCKG
