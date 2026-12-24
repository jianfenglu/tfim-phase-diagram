module
public import TFIMCKG.ExteriorLRShellInteraction
public import TFIMCKG.ExteriorTiltedPlanarShell
public import TFIMCKG.ExteriorTiltLRComm

/-! The inactive term in literal (6.5). The sum is charged to actual
planar distance shells with the finite anchor multiplicity. The bound
contains no lattice volume or diameter; existing scalar uniform layer
summability pays the remaining half of the stretched exponential. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
variable {L : ℕ}

theorem exterior_tilt_anchored_shell_card
    {q : Type*} [Fintype q] [DecidableEq q] (b : Boundary) (i : Site L)
    (anchor : q→Site L) (m : ℕ)
    (hM : ∀v,(Finset.univ.filter (fun j:q=>anchor j=v)).card≤m) (r : ℕ) :
    ((Finset.univ : Finset q).filter fun j=>(tfimCutGraph L b).dist i (anchor j)=r).card≤
      4*m*(r+1) := by
  let V := (Finset.univ : Finset (Site L)).filter fun v=>(tfimCutGraph L b).dist i v=r
  let S (v : Site L) := Finset.univ.filter (fun j:q=>anchor j=v)
  have hSub : Finset.univ.filter (fun j=>(tfimCutGraph L b).dist i (anchor j)=r)⊆V.biUnion S := by
    intro j hj
    apply Finset.mem_biUnion.mpr
    exact ⟨anchor j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩,by simp [S]⟩
  have hc := exterior_tilt_tfim_shell_card b i r
  calc
    _ ≤ (V.biUnion S).card := Finset.card_le_card hSub
    _ ≤ V.card*m := Finset.card_biUnion_le_card_mul _ _ _ (fun v _=>hM v)
    _ ≤ (4*(r+1))*m := Nat.mul_le_mul_right m hc
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem exterior_tilt_inactive_shell_tail (a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0≤C ∧
      ∀ {q : Type} [Fintype q] [DecidableEq q] (L : ℕ) (b : Boundary)
        (i : Site L) (anchor : q→Site L) (m : ℕ),
        (∀v,(Finset.univ.filter (fun j:q=>anchor j=v)).card≤m) →
        ∀ (I : Finset q) (ρ : ℕ) (D : ExteriorLROp (Site L)) (T : q→ExteriorLROp (Site L))
          (A : ℝ),0≤A →
        (∀j∈I,ρ≤(tfimCutGraph L b).dist i (anchor j)) →
        (∀j∈I,‖exteriorTiltCLMComm (T j) D‖≤A*
          Real.exp (-a*Real.sqrt (Real.sqrt ((tfimCutGraph L b).dist i (anchor j):ℝ)))) →
        ‖exteriorTiltCLMComm (∑j∈I,T j) D‖≤
          C*(m:ℝ)*A*Real.exp (-(a/2)*Real.sqrt (Real.sqrt (ρ:ℝ))) := by
  obtain ⟨C,hC,hBudget⟩ := exterior_lr_uniform_layer_budget a ha
  refine ⟨4*C,by positivity,?_⟩
  intro q _ _ L b i anchor m hm I ρ D T A hA hρ hTerm
  let d j := (tfimCutGraph L b).dist i (anchor j)
  let f j := ‖exteriorTiltCLMComm (T j) D‖
  let F (r : ℕ) := I.filter fun j=>d j=r
  let root (r : ℕ) := Real.sqrt (Real.sqrt (r:ℝ))
  let J := I.image d
  let N := (J.sup id)+1
  have hRange : J⊆Finset.range N := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj))
  have hEq : exteriorTiltCLMComm (∑j∈I,T j) D=∑j∈I,exteriorTiltCLMComm (T j) D := by
    unfold exteriorTiltCLMComm
    rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  have hgroup : (∑j∈I,f j)=∑r∈J,∑j∈F r,f j := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun j hj=>Finset.mem_image_of_mem d hj) _
  have hf (r : ℕ) (hr : r∈J) :
      (∑j∈F r,f j)≤(4*(m:ℝ)*A*Real.exp (-(a/2)*root ρ))*
          ((2*(r:ℝ)+1)^6*Real.exp (-(a/2)*root r)) := by
    obtain ⟨j,hj,hjr⟩ := Finset.mem_image.mp hr
    have hρr : ρ≤r := hjr ▸ hρ j hj
    have hC' : (F r).card≤4*m*(r+1) :=
      (Finset.card_le_card (show F r⊆Finset.univ.filter (fun j=>d j=r) from by
        intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩)).trans
        (exterior_tilt_anchored_shell_card b i anchor m hm r)
    have hCr : ((F r).card:ℝ)≤4*(m:ℝ)*((r:ℝ)+1) := by exact_mod_cast hC'
    have hrn : (r:ℝ)+1≤(2*(r:ℝ)+1)^6 := by
      have h1 : 1≤2*(r:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) r]
      exact (by linarith [Nat.cast_nonneg (α:=ℝ) r] : (r:ℝ)+1≤2*(r:ℝ)+1).trans
        (by simpa using pow_le_pow_right₀ h1 (show 1≤(6:ℕ) by norm_num))
    have hExp : Real.exp (-a*root r)≤
        Real.exp (-(a/2)*root ρ)*Real.exp (-(a/2)*root r) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hroot : root ρ≤root r := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast hρr))
      nlinarith only [mul_le_mul_of_nonneg_left hroot ha.le]
    calc
      _ ≤ ∑ _j∈F r,A*Real.exp (-a*root r) := by
        apply Finset.sum_le_sum
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkI,hkr⟩
        have h := hTerm k hkI
        change f k≤A*Real.exp (-a*root (d k)) at h
        rwa [hkr] at h
      _ = ((F r).card:ℝ)*(A*Real.exp (-a*root r)) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (4*(m:ℝ)*((r:ℝ)+1))*(A*(Real.exp (-(a/2)*root ρ)*Real.exp (-(a/2)*root r))) := by gcongr
      _ ≤ _ := by
        calc
          _ ≤ (4*(m:ℝ)*(2*(r:ℝ)+1)^6)*(A*(Real.exp (-(a/2)*root ρ)*Real.exp (-(a/2)*root r))) := by gcongr
          _ = _ := by ring
  have hConst : 0≤4*(m:ℝ)*A*Real.exp (-(a/2)*root ρ) := by positivity
  have hSum : (∑r∈J,(2*(r:ℝ)+1)^6*Real.exp (-(a/2)*root r))≤C :=
    (Finset.sum_le_sum_of_subset_of_nonneg hRange (fun r _ _=>by positivity)).trans (hBudget N)
  rw [hEq]
  calc
    _ ≤ ∑j∈I,f j := norm_sum_le ..
    _ = ∑r∈J,∑j∈F r,f j := hgroup
    _ ≤ ∑r∈J,(4*(m:ℝ)*A*Real.exp (-(a/2)*root ρ))*
      ((2*(r:ℝ)+1)^6*Real.exp (-(a/2)*root r)) := Finset.sum_le_sum hf
    _ ≤ (4*(m:ℝ)*A*Real.exp (-(a/2)*root ρ))*C := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hSum hConst
    _ = _ := by unfold root; ring

end TFIMCKG
