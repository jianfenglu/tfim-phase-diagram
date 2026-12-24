module

public import TFIMCKG.NewResults.Surface.Rise
public import TFIMCKG.NewResults.AspectFree.Bounded

/-!
# Uniform choice of the two scales in the free-cylinder argument

Appendix J.4.2–3, L5101–5131. First fix the aspect multiplier using
the geometric tail at short heights and the odd mass at the middle
height. Then choose the mesh at each d. The comparison length L and
the choice of affine function do not enter that threshold.
-/

public section
namespace TFIMCKG
open Filter

theorem critical_freeTraceRise_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ (m : ℕ) (q η C : ℝ), 5 ≤ m ∧ 0 < q ∧ 0 < C ∧ 4*q ≤ η ∧
      5*q * ((m:ℝ)^2 * (1+C)) < (η/2)^2 ∧
      ∀ d : ℕ, 1 ≤ d → ∀ᶠ M in atTop, FreeTraceRise K g M (m*d) d m q η C := by
  intro K
  obtain ⟨B,hB,hs⟩ := critical_free_tail hBG g hg
  obtain ⟨c,hc,hr⟩ := critical_free_winding_of_inputs hBG g hg 3
  obtain ⟨C,hC,hu⟩ := critical_free_trace_of_inputs hBG g hg 3
  have hη := Real.log_pos (by linarith only [hc] : 1 < 1+c/2)
  obtain ⟨k,hk,hq,ht⟩ := exists_middle_moment_scale B hη C
  let m := 3*B*k
  have hm : 5 ≤ m := by
    have h := Nat.mul_le_mul (show 9 ≤ 3*B by omega) hk
    unfold m
    omega
  refine ⟨m,(1/3:ℝ)^k,_,C,hm,by positivity,hC,hq,ht,fun d hd => ?_⟩
  have hW : 5 ≤ m*d := by simpa only [mul_one] using Nat.mul_le_mul hm hd
  have hU (j) (hj : j ≤ 2*m) : (j+1)*d ≤ 3*(m*d) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hcyl := (hr ((m+1)*d) (m*d) (Nat.mul_pos (Nat.succ_pos _) hd)
    (by omega) (hU m (by omega)) (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))).1
  have he := (eventually_all_finset (Finset.range 3)).mpr
    (fun j _ => hs ((j+1)*d) (Nat.mul_pos (Nat.succ_pos _) hd))
  have hf := (eventually_all_finset (Finset.range (2*m+1))).mpr
    (fun j hj => hu ((j+1)*d) (m*d) hW (hU j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  filter_upwards [hcyl,he,hf] with M hM he' hf'
  constructor
  · intro j hj S
    refine (he' j (Finset.mem_range.mpr (by omega)) S k (m*d) hk ?_).1
    calc
      _ ≤ 3*d*B*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by omega)))
      _ = m*d := by unfold m; ring
  · intro S
    have hp := (hM.trans (S.twist_le_odd (by omega : 1 ≤ m*d))).trans
      (mul_le_mul_of_nonneg_left (S.oddMass_le (by omega : 1 ≤ m*d)) zero_le_two)
    exact Real.log_le_log (by positivity) (add_le_add_right (by linarith only [hp]) 1)
  · exact fun j hj => hf' j (Finset.mem_range.mpr (by omega))

/-- On every sufficiently fine mesh, any affine majorant through the
first point has a substantial error on this fixed list of heights. -/
theorem critical_affine_error_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ (m : ℕ) (c C : ℝ), 5 ≤ m ∧ 0 < c ∧ 0 < C ∧
      ∀ d : ℕ, 1 ≤ d → ∀ᶠ M in atTop, ∀ L : ℕ, m*d ≤ L → ∀ I β : ℝ,
      (∀ j : ℕ, j ≤ 2*m → cylinderLogZ K g K 0 M L d + j * β -
        cylinderLogZ K g K 0 M L ((j+1)*d) ∈ Set.Icc 0 I) →
      c * (L:ℝ) / d - C ≤ I := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨m,q,η,C,hm,hq,hC,hη,ht,hr⟩ := critical_freeTraceRise_of_inputs hBG g hg
  refine ⟨m,q/m,C,hm,by positivity,hC,fun d hd => ?_⟩
  filter_upwards [hr d hd] with M hM L hl I β hf
  have hW : 1 ≤ m*d := Nat.mul_pos (by omega) hd
  have hL := hW.trans hl
  have ha := hM.affine_error hK hd (by omega) hW hl hq.le hη ht hf
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity),Nat.cast_mul] at ha
  rw [sub_le_iff_le_add,div_mul_eq_mul_div,div_div,div_le_iff₀ (by positivity)]
  linarith only [ha]

/-- The mesh version of (J.33). There is no lower cutoff on d. -/
theorem critical_seamDeletionInteraction_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ (A : ℕ) (c C : ℝ), 2 ≤ A ∧ 0 < c ∧ 0 < C ∧
      ∀ d : ℕ, 1 ≤ d → ∀ᶠ M in atTop, ∀ L : ℕ, A*d ≤ L →
        c * (L:ℝ) / d - C ≤ seamDeletionInteraction K g M L d := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨m,c,C,hm,hc,hC,ha⟩ := critical_affine_error_of_inputs hBG g hg
  refine ⟨2*m+1,c,C,by omega,hc,hC,fun d hd => ?_⟩
  filter_upwards [ha d hd] with M hM L hL
  obtain ⟨S⟩ := exists_cylinderSpectrum hK g K L M
  have hdL : d < L := by
    have := (Nat.mul_le_mul_right d (by omega : 2 ≤ 2*m+1)).trans hL
    omega
  apply hM L ((Nat.mul_le_mul_right d (by omega)).trans hL) _ (d * Real.log S.root)
  intro j hj
  have hh : (j+1)*d ≤ L := (Nat.mul_le_mul_right d (by omega)).trans hL
  have he := seamDeletionInteraction_dominates S hd (by rw [Nat.succ_mul]; omega) hh hdL
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,show
    (((j:ℝ)+1)*d-d) * Real.log S.root = j*(d * Real.log S.root) by ring] at he
  exact he

end TFIMCKG
