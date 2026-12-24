module

public import TFIMCKG.NewResults.Slab.Replica
public import TFIMCKG.OrderedTrotterKernel
import TFIMCKG.CriticalSimonExpansion

/-!
# Orientation mass of a periodic replica color history

For the periodic-time variant of Appendix L.1.2 (pp. 153–154, L5705–L5723),
a color change deletes the corresponding temporal orientation coupling.
In the finite high-temperature expansion the only sourceless edge sets
are the empty set and the whole circle. The latter contributes only if
the color never changes. Edge labels retain the loop for one time slice
and the two parallel edges for two slices.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {M : ℕ}

/-- Time edges where the two-replica color changes, including the seam. -/
def slabJumps (c : Fin (M+1) → Bool) : Finset (Fin (M+1)) :=
  Finset.univ.filter fun t => c t ≠ c (t+1)

@[simp] theorem mem_slabJumps (c : Fin (M+1) → Bool) (t : Fin (M+1)) :
    t ∈ slabJumps c ↔ c t ≠ c (t+1) := by
  simp only [slabJumps, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Orientation weight for a fixed color history and doubled coupling `J`. -/
def slabOrientationWeight (J : ℝ) (c s : Fin (M+1) → Bool) : ℝ :=
  ∏ t, if c t = c (t+1) then Real.exp (J * spin (s t) * spin (s (t+1))) else 1

private theorem simonFlow_cycle_eq_zero_iff (f : Fin (M+1) → SimonBit) :
    simonFlow id (fun i => i+1) f = 0 ↔ f = 0 ∨ f = 1 := by
  have hflow (i : Fin (M+1)) :
      simonFlow id (fun j => j+1) f (i+1) = f (i+1) + f i := by
    simp [simonFlow, simonPair, simonDelta, mul_add, Finset.sum_add_distrib, mul_ite]
  constructor
  · intro hf
    have hstep (i : Fin (M+1)) : f (i+1) = f i := by
      apply add_right_cancel (b := f i)
      rw [← hflow, hf, Pi.zero_apply, simonBit_add_self]
    have hc (i : Fin (M+1)) : f i = f 0 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => rw [← Fin.coeSucc_eq_succ, hstep, ih]
    rcases simonBit_eq_zero_or_one (f 0) with h|h
    · exact Or.inl (funext fun i => (hc i).trans h)
    · exact Or.inr (funext fun i => (hc i).trans h)
  · intro hf
    funext i
    obtain ⟨j, rfl⟩ := (Equiv.addRight (1 : Fin (M+1))).surjective i
    change simonFlow id (fun i => i+1) f (j+1) = 0
    rw [hflow]
    rcases hf with h|h <;> rw [h] <;> exact simonBit_add_self _

private theorem simonSourceSum_cycle_zero (w : Fin (M+1) → ℝ) :
    simonSourceSum id (fun t => t+1) w 0 = 1 + ∏ t, w t := by
  unfold simonSourceSum
  refine (Finset.sum_subset (s₁ := {0,1}) ?_ ?_).symm.trans ?_
  · intro f _
    simp only [Finset.mem_univ]
  · intro f _ hf
    rw [ite_eq_right]
    exact fun h => hf (by simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (simonFlow_cycle_eq_zero_iff f).mp h)
  · rw [Finset.sum_pair zero_ne_one]
    simp [simonFlow_cycle_eq_zero_iff, simonWeight, simonLocalWeight]

/-- Periodic Ising partition function with arbitrary time-dependent couplings. -/
theorem sum_fkSpinWeight_cycle (J : Fin (M+1) → ℝ) :
    (∑ s, fkSpinWeight id (fun t => t+1) J s) =
      (∏ t, Real.cosh (J t)) * 2 ^ (M+1) * (1 + ∏ t, Real.tanh (J t)) := by
  have h := simonSpinWeight_sourceExpansion id (fun t => t+1) J 0
  rw [simonSourceSum_cycle_zero] at h
  simp only [Pi.zero_apply, simonChar_zero, Finset.prod_const_one, one_mul, Fintype.card_fin] at h
  convert h using 1
  congr 2
  exact Subsingleton.elim _ _

theorem slabOrientationWeight_eq_fkSpinWeight (J : ℝ) (c s : Fin (M+1) → Bool) :
    slabOrientationWeight J c s =
      fkSpinWeight id (fun t => t+1) (fun t => if c t = c (t+1) then J else 0) s := by
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases h : c t = c (t+1) <;> simp [h]

/-- Identify the doubled temporal coupling with the replica color marginal. -/
theorem replicaMass_cycle (K : ℝ) (c : Fin (M+1) → Bool) :
    replicaMass id (fun t => t+1) (fun _ => K) c = ∑ s, slabOrientationWeight (2*K) c s := by
  unfold replicaMass
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [slabOrientationWeight_eq_fkSpinWeight]
  rfl

private theorem prod_cosh_slab (J : ℝ) (c : Fin (M+1) → Bool) :
    (∏ t, Real.cosh (if c t = c (t+1) then J else 0)) * 2 ^ (M+1) =
      (2 * Real.cosh J) ^ (M+1) * (Real.cosh J)⁻¹ ^ (slabJumps c).card := by
  have h (t : Fin (M+1)) : Real.cosh (if c t = c (t+1) then J else 0) =
      Real.cosh J * (if c t ≠ c (t+1) then (Real.cosh J)⁻¹ else 1) := by
    by_cases he : c t = c (t+1) <;> simp [he, (Real.cosh_pos J).ne']
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.prod_filter, Finset.prod_const, mul_pow]
  rw [mul_comm _ (2 ^ (M+1)), ← mul_assoc]
  rfl

private theorem prod_tanh_slab (J : ℝ) (c : Fin (M+1) → Bool) :
    (∏ t, Real.tanh (if c t = c (t+1) then J else 0)) =
      if slabJumps c = ∅ then Real.tanh J ^ (M+1) else 0 := by
  by_cases h : slabJumps c = ∅
  · have he (t : Fin (M+1)) : c t = c (t+1) := by
      by_contra hd
      have hm := (mem_slabJumps c t).mpr hd
      rw [h] at hm
      exact Finset.notMem_empty t hm
    rw [ite_eq_left h]
    calc
      _ = ∏ _t : Fin (M+1), Real.tanh J := by
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [ite_eq_left (he t)]
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right h]
    obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr h
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    rw [ite_eq_right ((mem_slabJumps c t).mp ht), Real.tanh_zero]

/-- The correction to the independent-edge mass vanishes as soon as a color jumps. -/
theorem sum_slabOrientationWeight (J : ℝ) (c : Fin (M+1) → Bool) :
    (∑ s, slabOrientationWeight J c s) =
      (2 * Real.cosh J) ^ (M+1) * (Real.cosh J)⁻¹ ^ (slabJumps c).card *
        (1 + if slabJumps c = ∅ then Real.tanh J ^ (M+1) else 0) := by
  simp_rw [slabOrientationWeight_eq_fkSpinWeight]
  rw [sum_fkSpinWeight_cycle, prod_cosh_slab, prod_tanh_slab]

/-- Uniform factor-two comparison on the entire periodic mesh. -/
theorem sum_slabOrientationWeight_div_bounds {J : ℝ} (hJ : 0 ≤ J) (c : Fin (M+1) → Bool) :
    1 ≤ (∑ s, slabOrientationWeight J c s) /
        ((2 * Real.cosh J) ^ (M+1) * (Real.cosh J)⁻¹ ^ (slabJumps c).card) ∧
    (∑ s, slabOrientationWeight J c s) /
        ((2 * Real.cosh J) ^ (M+1) * (Real.cosh J)⁻¹ ^ (slabJumps c).card) ≤ 2 := by
  have hd : 0 < (2 * Real.cosh J) ^ (M+1) * (Real.cosh J)⁻¹ ^ (slabJumps c).card := by
    have hc := Real.cosh_pos J
    positivity
  rw [sum_slabOrientationWeight, mul_div_cancel_left₀ _ hd.ne']
  split
  · have ht : 0 ≤ Real.tanh J := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hJ) (Real.cosh_pos _).le
    refine ⟨le_add_of_nonneg_right (pow_nonneg ht _), ?_⟩
    rw [← one_add_one_eq_two]
    exact add_le_add_right (pow_le_one₀ ht (Real.tanh_lt_one J).le) _
  · norm_num

/-- A jump has precisely the off-diagonal to diagonal transfer ratio at double rate. -/
theorem inv_cosh_two_mul_trotterTemporalIsing {δ : ℝ} (hδ : 0 < δ) :
    (Real.cosh (2 * trotterTemporalIsing δ))⁻¹ = Real.tanh (2 * δ) := by
  have hs := Real.sinh_pos_iff.mpr hδ
  have hc := Real.cosh_pos δ
  have ht : 0 < Real.tanh δ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hs hc
  rw [trotterTemporalIsing, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    Real.cosh_neg, Real.cosh_log ht, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_two_mul, Real.cosh_two_mul]
  field_simp
  ring

/-- The bare periodic replica color mass at step `g / (M+1)` has the jump
weight of the doubled-rate telegraph, up to a uniform factor of two. -/
theorem replicaMass_cycle_trotter_div_bounds {g : ℝ} (hg : 0 < g) (c : Fin (M+1) → Bool) :
    let δ := g / ((M+1 : ℕ) : ℝ)
    let K := trotterTemporalIsing δ
    let Z := (2 * Real.cosh (2*K)) ^ (M+1) * Real.tanh (2*δ) ^ (slabJumps c).card
    1 ≤ replicaMass id (fun t => t+1) (fun _ => K) c / Z ∧
      replicaMass id (fun t => t+1) (fun _ => K) c / Z ≤ 2 := by
  intro δ K Z
  have hδ : 0 < δ := div_pos hg (by positivity)
  have ht : 0 < Real.tanh δ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hδ) (Real.cosh_pos _)
  have hK : 0 ≤ K :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos ht.le (Real.tanh_lt_one _).le)) (by norm_num)
  unfold Z
  rw [replicaMass_cycle, ← inv_cosh_two_mul_trotterTemporalIsing hδ]
  exact sum_slabOrientationWeight_div_bounds (mul_nonneg (by norm_num) hK) c

end TFIMCKG
