module
public import TFIMCKG.ExteriorLRSpinMetric
public import TFIMCKG.TransportStretchedTail
public import Mathlib.Tactic.FieldSimp

/-! Physical open-ball overlaps and bounded anchor multiplicity for the
finite-layer Lieb–Robinson kernel. The scalar summable layer budget is
kept explicit; this module makes no conjugation-locality claim. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators

theorem exterior_lr_anchor_fiber_count {q ι : Type*} [Fintype q] [DecidableEq ι]
    (i : q→ι) (m : ℕ)
    (hMult : ∀x,(Finset.univ.filter (fun a:q=>i a=x)).card≤m) (B : Finset ι) :
    (Finset.univ.filter (fun a:q=>i a∈B)).card≤m*B.card := by
  classical
  let S := Finset.univ.filter (fun a:q=>i a∈B)
  have hm : (S : Set q).MapsTo i (B : Set ι) := by
    intro a ha
    exact (Finset.mem_filter.mp ha).2
  calc
    _ = ∑ x∈B,(S.filter (fun a=>i a=x)).card :=
      Finset.card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _x∈B,m := by
      apply Finset.sum_le_sum
      intro x _
      apply (Finset.card_le_card ?_).trans (hMult x)
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

theorem exterior_lr_spin_shell_pair_geometry {L : ℕ} (b : Boundary)
    (z u v : Site L) (l : ℕ)
    (hu : u∈spinLightConeBall b z l) (hv : v∈spinLightConeBall b z l) :
    (tfimCutGraph L b).dist u v≤2*l := by
  have hzu := (mem_spinLightConeBall_iff_dist b z u l).mp hu
  have hzv := (mem_spinLightConeBall_iff_dist b z v l).mp hv
  have h := (tfimCutGraph_reachable b u z).dist_triangle_left v
  rw [show (tfimCutGraph L b).dist u z=(tfimCutGraph L b).dist z u
    from (tfimCutGraph L b).dist_comm] at h
  omega

theorem exterior_lr_spin_shell_pair_count {L : ℕ} (b : Boundary)
    {q : Type*} [Fintype q] (i : q→Site L) (m : ℕ)
    (hMult : ∀x,(Finset.univ.filter (fun a:q=>i a=x)).card≤m)
    (u v : Site L) (l : ℕ) :
    (Finset.univ.filter (fun a:q=>u∈spinLightConeBall b (i a) l ∧
      v∈spinLightConeBall b (i a) l)).card≤m*(2*l+1)^2 := by
  classical
  let B := spinLightConeBall b u l
  have hsub : (Finset.univ.filter (fun a:q=>u∈spinLightConeBall b (i a) l ∧
      v∈spinLightConeBall b (i a) l))⊆Finset.univ.filter (fun a:q=>i a∈B) := by
    intro a ha
    have hh := (Finset.mem_filter.mp ha).2.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    apply (mem_spinLightConeBall_iff_dist b u (i a) l).mpr
    rw [(tfimCutGraph L b).dist_comm]
    exact (mem_spinLightConeBall_iff_dist b (i a) u l).mp hh
  exact (Finset.card_le_card hsub).trans
    ((exterior_lr_anchor_fiber_count i m hMult B).trans
      (Nat.mul_le_mul_left m (card_spinLightConeBall_le_square b u l)))

theorem exterior_lr_one_shell_payment (κ r l : ℝ)
    (hκ : 0≤κ) (hr : 0≤r) (hl : 0≤l) (hd : r≤2*l) :
    (2*l+1)^2*Real.exp (-κ*Real.sqrt (Real.sqrt l))≤
      exteriorLRWeight (κ/4) r*((2*l+1)^6*Real.exp (-(κ/2)*Real.sqrt (Real.sqrt l))) := by
  let Q (x : ℝ) := Real.sqrt (Real.sqrt x)
  have hq : Q r≤2*Q l := by
    rw [two_mul]
    exact exterior_lr_quarter_root_triangle r l l hl hl (by linarith only [hd])
  have hExpo : Real.exp (-κ*Q l)≤Real.exp (-(κ/4)*Q r)*Real.exp (-(κ/2)*Q l) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hκ (sub_nonneg.mpr hq)]
  have hpower : (1+r)^4≤(2*l+1)^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hd]) 4
  have hPoly : (2*l+1)^2≤exteriorLRPoly r*(2*l+1)^6 := by
    unfold exteriorLRPoly
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left hpower (sq_nonneg _)).trans_eq (by ring)
  change (2*l+1)^2*Real.exp (-κ*Q l)≤
    (Real.exp (-(κ/4)*Q r)*exteriorLRPoly r)*((2*l+1)^6*Real.exp (-(κ/2)*Q l))
  calc
    _ ≤ (exteriorLRPoly r*(2*l+1)^6)*
        (Real.exp (-(κ/4)*Q r)*Real.exp (-(κ/2)*Q l)) := by
          exact mul_le_mul hPoly hExpo (Real.exp_pos _).le (by
            exact mul_nonneg (exterior_lr_poly_nonneg _ hr) (pow_nonneg (by positivity) _))
    _ = _ := by ring

/-- All physical pair incidences of the finite shell family, with the
actual graph metric and uniformly bounded label multiplicity. -/
theorem exterior_lr_tfim_shell_kernel_bound {L : ℕ} (b : Boundary)
    {q : Type*} [Fintype q] (i : q→Site L) (m N : ℕ)
    (hMult : ∀x,(Finset.univ.filter (fun a:q=>i a=x)).card≤m)
    (J : q→ℕ→ℝ) (J₀ κ D : ℝ) (hJ₀ : 0≤J₀) (hκ : 0≤κ)
    (hJ : ∀ a l,J a l≤J₀*Real.exp (-κ*Real.sqrt (Real.sqrt (l:ℝ))))
    (hPaid : (∑ l∈Finset.range N,(2*(l:ℝ)+1)^6*
      Real.exp (-(κ/2)*Real.sqrt (Real.sqrt (l:ℝ))))≤D) (u v : Site L) :
    (∑ l∈Finset.range N,∑a,if u∈spinLightConeBall b (i a) l ∧ v∈spinLightConeBall b (i a) l
       then J a l else 0)≤
      ((m:ℝ)*J₀*D)*exteriorLRWeight (κ/4) ((tfimCutGraph L b).dist u v:ℝ) := by
  classical
  let r := ((tfimCutGraph L b).dist u v:ℝ)
  let F := exteriorLRWeight (κ/4) r
  let g l := (2*(l:ℝ)+1)^6*Real.exp (-(κ/2)*Real.sqrt (Real.sqrt (l:ℝ)))
  have hr : 0≤r := Nat.cast_nonneg _
  have hf : 0≤F := exterior_lr_weight_nonneg _ _ hr
  have hdom (l : ℕ) :
      (∑ a,if u∈spinLightConeBall b (i a) l ∧ v∈spinLightConeBall b (i a) l then J a l else 0)≤
        ((m:ℝ)*J₀*F)*g l := by
    let A := Finset.univ.filter (fun a:q=>u∈spinLightConeBall b (i a) l ∧
      v∈spinLightConeBall b (i a) l)
    rw [←Finset.sum_filter]
    change (∑ a∈A,J a l)≤_
    by_cases hA : A.Nonempty
    · obtain ⟨a,ha⟩ := hA
      have hh := (Finset.mem_filter.mp ha).2
      have hd : r≤2*(l:ℝ) := by
        unfold r
        exact_mod_cast exterior_lr_spin_shell_pair_geometry b (i a) u v l hh.1 hh.2
      have hc : (A.card:ℝ)≤(m:ℝ)*(2*(l:ℝ)+1)^2 := by
        unfold A
        exact_mod_cast exterior_lr_spin_shell_pair_count b i m hMult u v l
      calc
        _ ≤ ∑ _a∈A,J₀*Real.exp (-κ*Real.sqrt (Real.sqrt (l:ℝ))) :=
          Finset.sum_le_sum (fun a _=>hJ a l)
        _ = (A.card:ℝ)*(J₀*Real.exp (-κ*Real.sqrt (Real.sqrt (l:ℝ)))) := by
          rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ ((m:ℝ)*(2*(l:ℝ)+1)^2)*(J₀*Real.exp (-κ*Real.sqrt (Real.sqrt (l:ℝ)))) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = ((m:ℝ)*J₀)*((2*(l:ℝ)+1)^2*Real.exp (-κ*Real.sqrt (Real.sqrt (l:ℝ)))) := by ring
        _ ≤ ((m:ℝ)*J₀)*(F*g l) := mul_le_mul_of_nonneg_left
          (exterior_lr_one_shell_payment κ r (l:ℝ) hκ hr (Nat.cast_nonneg _) hd) (by positivity)
        _ = _ := by ring
    · have he : A=∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      rw [he,Finset.sum_empty]
      have hgl : 0≤g l := by unfold g; positivity
      positivity
  calc
    _ ≤ ∑ l∈Finset.range N,((m:ℝ)*J₀*F)*g l := Finset.sum_le_sum (fun l _=>hdom l)
    _ = ((m:ℝ)*J₀*F)*(∑ l∈Finset.range N,g l) := by rw [Finset.mul_sum]
    _ ≤ ((m:ℝ)*J₀*F)*D := mul_le_mul_of_nonneg_left hPaid (by positivity)
    _ = _ := by change ((m:ℝ)*J₀*F)*D=((m:ℝ)*J₀*D)*F; ring

/-- The layer budget is genuinely uniform in the saturation diameter. -/
theorem exterior_lr_uniform_layer_budget (κ : ℝ) (hκ : 0<κ) :
    ∃ D : ℝ,0≤D ∧ ∀ N : ℕ,
      (∑ l∈Finset.range N,(2*(l:ℝ)+1)^6*
        Real.exp (-(κ/2)*Real.sqrt (Real.sqrt (l:ℝ))))≤D := by
  let g (l : ℕ) := (2*(l:ℝ)+1)^6*Real.exp (-(κ/2)*Real.sqrt (Real.sqrt (l:ℝ)))
  obtain ⟨C,hC,hpow⟩ := transport_stretched_to_power (κ/2) (1/4) (by positivity) (by norm_num) 8
  let h (l : ℕ) := (64*C)*(1/((l:ℝ)+1)^2)
  have hh : Summable h := by
    have hh₀ : Summable (fun l : ℕ=>1/(l:ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    apply (((summable_nat_add_iff 1).mpr hh₀).mul_left (64*C)).congr
    intro l
    simp only [h,Nat.cast_add,Nat.cast_one]
  have hdom (l : ℕ) : g l≤h l := by
    have hl : (0:ℝ)≤l := Nat.cast_nonneg _
    have hroot : Real.sqrt (Real.sqrt (l:ℝ))=(l:ℝ)^(1/4:ℝ) := by
      simp only [Real.sqrt_eq_rpow,←Real.rpow_mul hl]
      norm_num
    have hpoly : (2*(l:ℝ)+1)^6≤64*((l:ℝ)+1)^6 := by
      have hb : 2*(l:ℝ)+1≤2*((l:ℝ)+1) := by linarith
      simpa only [mul_pow,show (2:ℝ)^6=64 by norm_num] using
        pow_le_pow_left₀ (by positivity : 0≤2*(l:ℝ)+1) hb 6
    unfold g
    rw [hroot]
    calc
      _ ≤ (64*((l:ℝ)+1)^6)*(C/(1+(l:ℝ))^8) :=
        mul_le_mul hpoly (hpow l) (Real.exp_pos _).le (by positivity)
      _ = h l := by
        unfold h
        rw [show (1:ℝ)+(l:ℝ)=(l:ℝ)+1 from add_comm ..]
        have hd : (l:ℝ)+1≠0 := by positivity
        field_simp [hd] <;> ring
  have hg : Summable g := hh.of_nonneg_of_le (fun l=>by unfold g; positivity) hdom
  refine ⟨∑'l,g l,tsum_nonneg (fun l=>by unfold g;positivity),?_⟩
  exact fun N=>hg.sum_le_tsum (Finset.range N) (fun l _=>by positivity)

end TFIMCKG
