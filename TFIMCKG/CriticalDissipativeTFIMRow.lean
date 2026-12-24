module
public import TFIMCKG.SpinBallGrowth

/-! Actual square-lattice (open or periodic) shell-row estimate. Two
ball counts are charged: one for the center whose ball contains the
tested site, and the other for its shell support cardinality. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

set_option maxHeartbeats 1500000 in
theorem criticalTFIMBallShellRow_uniform (C a : ℝ) (hC : 0≤C) (ha : 0<a) :
    ∃ κ : ℝ,0≤κ ∧ ∀ (L : ℕ) (b : Boundary) (N : ℕ)
      (q : Site L×Fin N→ℝ)
      (_hDecay : ∀ j,q j≤C*Real.exp (-a*(j.2.val:ℝ)))
      (x : Site L),
      (∑ j : Site L×Fin N,if x∈spinLightConeBall b j.1 (j.2.val+1) then
        (2*q j)*((spinLightConeBall b j.1 (j.2.val+1)).card:ℝ)*
          Real.exp ((a/4)*(2*((j.2.val:ℝ)+1))) else 0)≤κ := by
  let W (r : ℕ) := ((2*(r:ℝ)+3)^2)
  let F (r : ℕ) := (2*C*Real.exp (a/2))*(W r)^2*Real.exp (-(a/2)*(r:ℝ))
  have hf₀ (r : ℕ) : 0≤F r := by
    dsimp [F,W]
    positivity
  have hF : Summable F := by
    -- Equivalently, shift the summable fourth-power/geometric series.
    let f (r : ℕ) := (r:ℝ)^4*Real.exp (-(a/2)*(r:ℝ))
    have hf : Summable f := Real.summable_pow_mul_exp_neg_nat_mul 4 (by linarith)
    have hShift : Summable (fun r : ℕ=>f (r+1)) := (summable_nat_add_iff (f:=f) 1).2 hf
    apply ((hShift.mul_left (162*C*(Real.exp (a/2))^2)).of_nonneg_of_le hf₀)
    intro r
    have hA : (2*(r:ℝ)+3)≤3*((r:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) r]
    have hW : (W r)^2≤81*((r:ℝ)+1)^4 := by
      dsimp [W]
      calc
        _ ≤ ((3*((r:ℝ)+1))^2)^2 := by gcongr
        _ = _ := by ring
    calc
      F r≤(2*C*Real.exp (a/2))*(81*((r:ℝ)+1)^4)*Real.exp (-(a/2)*(r:ℝ)) := by
        dsimp [F]
        gcongr
      _=(162*C*(Real.exp (a/2))^2)*(((r+1:ℕ):ℝ)^4*
        Real.exp (-(a/2)*((r+1:ℕ):ℝ))) := by
        push_cast
        rw [show -(a/2)*(r:ℝ)=a/2+(-(a/2)*((r:ℝ)+1)) by ring,Real.exp_add]
        ring
  refine ⟨∑' r,F r,tsum_nonneg hf₀,?_⟩
  intro L b N q hDecay x
  rw [show (∑ j : Site L×Fin N,if x∈spinLightConeBall b j.1 (j.2.val+1) then
        (2*q j)*((spinLightConeBall b j.1 (j.2.val+1)).card:ℝ)*Real.exp ((a/4)*(2*((j.2.val:ℝ)+1))) else 0)=
      ∑ r : Fin N,∑ y : Site L,if x∈spinLightConeBall b y (r.val+1) then
        (2*q (y,r))*((spinLightConeBall b y (r.val+1)).card:ℝ)*Real.exp ((a/4)*(2*((r.val:ℝ)+1))) else 0 by
      rw [Fintype.sum_prod_type,Finset.sum_comm]]
  have hLocal (r : Fin N) :
      (∑ y : Site L,if x∈spinLightConeBall b y (r.val+1) then
        (2*q (y,r))*((spinLightConeBall b y (r.val+1)).card:ℝ)*
          Real.exp ((a/4)*(2*((r.val:ℝ)+1))) else 0)≤F r.val := by
    have hFlip (y : Site L) : x∈spinLightConeBall b y (r.val+1) ↔ y∈spinLightConeBall b x (r.val+1) := by
      rw [mem_spinLightConeBall_iff_dist,mem_spinLightConeBall_iff_dist,SimpleGraph.dist_comm]
    simp_rw [hFlip]
    rw [←Finset.sum_filter]
    have hs : Finset.univ.filter (fun y : Site L=>y∈spinLightConeBall b x (r.val+1))=
        spinLightConeBall b x (r.val+1) := by ext; simp
    rw [hs]
    calc
      _ ≤ ∑ y∈spinLightConeBall b x (r.val+1),
          (2*(C*Real.exp (-a*(r.val:ℝ))))*W r.val*Real.exp ((a/4)*(2*((r.val:ℝ)+1))) := by
        apply Finset.sum_le_sum
        intro y _
        have hc : ((spinLightConeBall b y (r.val+1)).card:ℝ)≤W r.val := by
          dsimp [W]
          exact_mod_cast card_spinLightConeBall_le_square b y (r.val+1)
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left (hDecay (y,r)) (by norm_num))
            hc (by positivity) (by positivity)) (Real.exp_pos _).le
      _ ≤ W r.val*((2*(C*Real.exp (-a*(r.val:ℝ))))*W r.val*
          Real.exp ((a/4)*(2*((r.val:ℝ)+1)))) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have hc : ((spinLightConeBall b x (r.val+1)).card:ℝ)≤W r.val := by
          dsimp [W]
          exact_mod_cast card_spinLightConeBall_le_square b x (r.val+1)
        exact mul_le_mul_of_nonneg_right hc (by dsimp [W]; positivity)
      _ = F r.val := by
        dsimp [F]
        rw [show (a/4)*(2*((r.val:ℝ)+1))=a/2+(a/2)*(r.val:ℝ) by ring,Real.exp_add,
          show -(a/2)*(r.val:ℝ)=-a*(r.val:ℝ)+(a/2)*(r.val:ℝ) by ring,Real.exp_add]
        ring
  calc
    _ ≤ ∑ r : Fin N,F r.val := Finset.sum_le_sum fun r _=>hLocal r
    _ = ∑ r∈Finset.range N,F r := Fin.sum_univ_eq_sum_range F N
    _ ≤ _ := hF.sum_le_tsum _ (fun r _=>hf₀ r)

theorem criticalTFIMBallShell_distance_variation {L : ℕ} (b : Boundary)
    (center x y source : Site L) (r : ℕ)
    (hx : x∈spinLightConeBall b center (r+1))
    (hy : y∈spinLightConeBall b center (r+1)) :
    ((tfimCutGraph L b).dist x source:ℝ)-((tfimCutGraph L b).dist y source:ℝ)≤
      2*((r:ℝ)+1) := by
  have hx' := (mem_spinLightConeBall_iff_dist b center x (r+1)).mp hx
  have hy' := (mem_spinLightConeBall_iff_dist b center y (r+1)).mp hy
  have hd := (tfimCutGraph_reachable b x center).dist_triangle_left y
  have hxc : (tfimCutGraph L b).dist x center<r+1 := by
    rw [SimpleGraph.dist_comm]; exact hx'
  have hxy : (tfimCutGraph L b).dist x y≤2*(r+1) := by omega
  have hsrc := (tfimCutGraph_reachable b x y).dist_triangle_left source
  have hsrc' :
      ((tfimCutGraph L b).dist x source:ℝ)≤
        ((tfimCutGraph L b).dist x y:ℝ)+((tfimCutGraph L b).dist y source:ℝ) := by exact_mod_cast hsrc
  have hxy' : ((tfimCutGraph L b).dist x y:ℝ)≤2*((r:ℝ)+1) := by exact_mod_cast hxy
  linarith

end TFIMCKG
