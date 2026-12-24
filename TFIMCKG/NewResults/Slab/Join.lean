module

public import TFIMCKG.NewResults.Slab.Pair
public import TFIMCKG.NewResults.Queries.Corners

/-!
# Summing possible first contacts across a cut

Adding nonnegative couplings of bounded total mass lets the correlation
pay for a sum over *all* choices of one added contact. A mean value
argument and the two pairings of four spins suffice, even with parallel
edges, loops and zero couplings.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
  (s d : E → V) {J P : E → ℝ}

def isingPairCov (J : E → ℝ) (a b x y : V) :=
  disorderedLawCov (disorderedSpinNormalized (fkSpinWeight s d J))
    (fun z => spin (z a) * spin (z b)) (fun z => spin (z x) * spin (z y))

theorem isingPairCov_comm (J : E → ℝ) (a b x y : V) :
    isingPairCov s d J a b x y = isingPairCov s d J a b y x := by
  unfold isingPairCov
  congr 1
  funext z
  exact mul_comm _ _

theorem disorderedIsingZeroTwoPoint_hasDerivAt (J W : E → ℝ) (a b : V) (t : ℝ) :
    HasDerivAt (fun r => disorderedIsingZeroTwoPoint s d (fun e => J e + r * W e) a b)
      (∑ e, W e * isingPairCov s d (fun i => J i + t * W i) a b (s e) (d e)) t := by
  let G (e : E) (z : SpinConfig V) := spin (z (s e)) * spin (z (d e))
  let F (z : SpinConfig V) := ∑ e, W e * G e z
  let w := fkSpinWeight s d J
  have hw (z) : 0 < w z := Finset.prod_pos fun _ _ => Real.exp_pos _
  have hd := disorderedLawMean_tiltedLaw_hasDerivAt_right (fun _ => 0) F
    (fun z => spin (z a) * spin (z b)) (fun z => (hw z).le) ⟨fun _ => false,hw _⟩ 0 t
  have he (r : ℝ) (z : SpinConfig V) :
      fkSpinWeight s d (fun e => J e + r * W e) z = w z * Real.exp (r * F z) := by
    rw [fkSpinWeight, show w = fkSpinWeight s d J from rfl, fkSpinWeight]
    unfold F G
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hl (r : ℝ) :
      disorderedSpinNormalized (fkSpinWeight s d (fun e => J e + r * W e)) =
        tiltedLaw w (fun _ => 0) F 0 r := by
    funext z
    simp only [disorderedSpinNormalized, tiltedLaw_apply, tiltedPartition_eq_sum, tiltedWeight,
      zero_mul, zero_add, he]
  simp only [disorderedIsingZeroTwoPoint_eq_mean, isingPairCov, hl]
  unfold F at hd
  rw [disorderedLawCov_linear] at hd
  exact hd

theorem disorderedIsingZeroTwoPoint_increment (hle : ∀ e, J e ≤ P e) (a b : V) :
    ∃ Q : E → ℝ, (∀ e, J e ≤ Q e) ∧ (∀ e, Q e ≤ P e) ∧
      disorderedIsingZeroTwoPoint s d P a b - disorderedIsingZeroTwoPoint s d J a b =
        ∑ e, (P e - J e) * isingPairCov s d Q a b (s e) (d e) := by
  let W (e : E) := P e - J e
  have hd := disorderedIsingZeroTwoPoint_hasDerivAt s d J W a b
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hw (e) : 0 ≤ W e := sub_nonneg.mpr (hle e)
  refine ⟨fun e => J e + r * W e, fun e => le_add_of_nonneg_right
    (mul_nonneg hr.1.le (hw e)), fun e => ?_, ?_⟩
  · exact (add_le_add_right (mul_le_of_le_one_left (hw e) hr.2.le) _).trans_eq
      (add_sub_cancel _ _)
  · have hP : (fun e => J e + 1 * W e) = P := by
      funext e
      simp only [one_mul,W,add_sub_cancel]
    simpa only [hP, zero_mul, add_zero, sub_zero, div_one, W] using he.symm

private theorem isingPairCov_insert {Q : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (h₁ : ∀ e, J e ≤ Q e) (h₂ : ∀ e, Q e ≤ P e) (a b x y : V) :
    disorderedIsingZeroTwoPoint s d J a x * disorderedIsingZeroTwoPoint s d J y b ≤
      isingPairCov s d Q a b x y + disorderedIsingZeroTwoPoint s d P a b := by
  have hQ (e) := (hJ e).trans (h₁ e)
  have h₃ := disorderedIsingZeroTwoPoint_mono s d hJ h₁
  refine (mul_le_mul (h₃ a x) (h₃ y b)
    (disorderedIsingZeroTwoPoint_mem_unit s d hJ y b).1
    (disorderedIsingZeroTwoPoint_mem_unit s d hQ a x).1).trans ?_
  refine (disorderedIsingZeroTwoPoint_mul_le_cov_add s d hQ a b x y).trans
    (add_le_add le_rfl ?_)
  exact (mul_le_of_le_one_right (disorderedIsingZeroTwoPoint_mem_unit s d hQ a b).1
    (disorderedIsingZeroTwoPoint_mem_unit s d hQ x y).2).trans
      (disorderedIsingZeroTwoPoint_mono s d hQ h₂ a b)

/-- Each proposed contact uses a different edge. Its orientation can
be selected independently of the orientation in the physical graph. -/
theorem disorderedIsingZeroTwoPoint_contacts (hJ : ∀ e, 0 ≤ J e)
    (hle : ∀ e, J e ≤ P e) (a b : V)
    (f : I ↪ E) (l r : I → V)
    (hf : ∀ i, (l i = s (f i) ∧ r i = d (f i)) ∨ (l i = d (f i) ∧ r i = s (f i))) :
    disorderedIsingZeroTwoPoint s d J a b +
      ∑ i, (P (f i) - J (f i)) * (disorderedIsingZeroTwoPoint s d J a (l i) *
        disorderedIsingZeroTwoPoint s d J (r i) b) ≤
      (1 + ∑ e, (P e - J e)) * disorderedIsingZeroTwoPoint s d P a b := by
  obtain ⟨Q,h₁,h₂,he⟩ := disorderedIsingZeroTwoPoint_increment s d hle a b
  let F (e : E) := (P e - J e) *
    (isingPairCov s d Q a b (s e) (d e) + disorderedIsingZeroTwoPoint s d P a b)
  have hF : ∀ e, 0 ≤ F e := fun e =>
    mul_nonneg (sub_nonneg.mpr (hle e)) (add_nonneg
      (disorderedLawCov_pair_nonneg s d (fun i => (hJ i).trans (h₁ i)) a b _ _)
      (disorderedIsingZeroTwoPoint_mem_unit s d (fun i => (hJ i).trans (hle i)) a b).1)
  have hs : ∑ i, F (f i) ≤ ∑ e, F e := by
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hF e)
  refine (add_le_add le_rfl (le_trans ?_ hs)).trans_eq ?_
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hle _))
    have h := isingPairCov_insert s d hJ h₁ h₂ a b (l i) (r i)
    rcases hf i with h₀ | h₀
    · simpa only [h₀.1,h₀.2] using h
    · rw [isingPairCov_comm]
      simpa only [h₀.1,h₀.2] using h
  · simp only [F, mul_add, Finset.sum_add_distrib, ← he, ← Finset.sum_mul]
    ring

end TFIMCKG
