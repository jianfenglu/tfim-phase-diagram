module

public import TFIMCKG.DisorderedDSSSimpleGraph

/-!
# Signed fields and hard pins in the finite DSS estimate

Appendix L.1.3 (p. 155, L5729) and L.3 (p. 162, L5910). The normalized
laws live on the full spin cube, including the pinned coordinates. A
field of increasing magnitude in the prescribed direction at each pin
retains the original zero-field comparator throughout the limit.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology

variable {V E : Type} [Fintype V] [DecidableEq V]

section Pinning
variable [Fintype E]

/-- Restrict the Ising weight to configurations agreeing with `p` on `P`. -/
def hardPinWeight (src dst : E → V) (J : E → ℝ) (h : V → ℝ)
    (P : Finset V) (p s : SpinConfig V) : ℝ :=
  if ∀ i ∈ P, s i = p i then disorderedIsingWeight src dst J h s else 0

theorem hardPinWeight_nonneg (src dst : E → V) (J : E → ℝ) (h : V → ℝ)
    (P : Finset V) (p s : SpinConfig V) :
    0 ≤ hardPinWeight src dst J h P p s := by
  unfold hardPinWeight
  exact ite_nonneg (disorderedIsingWeight_pos src dst J h s).le le_rfl

theorem hardPinWeight_sum_pos (src dst : E → V) (J : E → ℝ) (h : V → ℝ)
    (P : Finset V) (p : SpinConfig V) :
    0 < ∑ s, hardPinWeight src dst J h P p s := by
  refine Finset.sum_pos' (fun s _ => hardPinWeight_nonneg src dst J h P p s)
    ⟨p, Finset.mem_univ _, ?_⟩
  rw [hardPinWeight, ite_eq_left (fun _ _ => rfl)]
  exact disorderedIsingWeight_pos src dst J h p

theorem hardPinWeight_law (src dst : E → V) (J : E → ℝ) (h : V → ℝ)
    (P : Finset V) (p : SpinConfig V) :
    disorderedFiniteLaw (disorderedSpinNormalized (hardPinWeight src dst J h P p)) := by
  have hZ := hardPinWeight_sum_pos src dst J h P p
  refine ⟨fun s => div_nonneg (hardPinWeight_nonneg src dst J h P p s) hZ.le, ?_⟩
  unfold disorderedSpinNormalized
  rw [← Finset.sum_div, div_self hZ.ne']

/-- A finite signed field that favors each prescribed spin by strength `t`. -/
def hardPinField (h : V → ℝ) (P : Finset V) (p : SpinConfig V) (t : ℝ) (i : V) : ℝ :=
  h i + if i ∈ P then t * spin (p i) else 0

private theorem hardPinField_scaled_weight (src dst : E → V) (J : E → ℝ) (h : V → ℝ)
    (P : Finset V) (p s : SpinConfig V) (t : ℝ) :
    Real.exp (-(t * P.card)) * disorderedIsingWeight src dst J (hardPinField h P p t) s =
      disorderedIsingWeight src dst J h s *
        Real.exp (t * ∑ i ∈ P, (spin (p i) * spin (s i) - 1)) := by
  have hfield : (∑ i, hardPinField h P p t i * spin (s i)) =
      (∑ i, h i * spin (s i)) + t * ∑ i ∈ P, spin (p i) * spin (s i) := by
    simp only [hardPinField, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      mul_assoc, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  unfold disorderedIsingWeight
  rw [hfield, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    mul_sub, sub_eq_add_neg, Real.exp_add, Real.exp_add]
  ac_rfl

private theorem tendsto_scaled_hardPinWeight (src dst : E → V) (J : E → ℝ) (h : V → ℝ)
    (P : Finset V) (p s : SpinConfig V) :
    Tendsto (fun t : ℝ => Real.exp (-(t * P.card)) *
      disorderedIsingWeight src dst J (hardPinField h P p t) s)
      atTop (𝓝 (hardPinWeight src dst J h P p s)) := by
  simp_rw [hardPinField_scaled_weight]
  unfold hardPinWeight
  split
  next hs =>
    have hzero : (∑ i ∈ P, (spin (p i) * spin (s i) - 1)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hs i hi]
      cases p i <;> norm_num [spin]
    simp only [hzero, mul_zero, Real.exp_zero, mul_one]
    exact tendsto_const_nhds
  next hs =>
    have hneg : (∑ i ∈ P, (spin (p i) * spin (s i) - 1)) < 0 := by
      push Not at hs
      obtain ⟨j, hj, hne⟩ := hs
      refine Finset.sum_neg' (fun i _ => ?_) ⟨j, hj, ?_⟩
      · cases p i <;> cases s i <;> norm_num [spin]
      · rw [Bool.eq_not_of_ne hne]
        cases p j <;> norm_num [spin]
    have he := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
    simpa only [Function.comp_apply, id_eq, mul_zero] using
      he.const_mul (disorderedIsingWeight src dst J h s)

/-- Diverging signed fields enforce arbitrary simultaneous pins. -/
theorem tendsto_disorderedSpinNormalized_hardPinWeight (src dst : E → V) (J : E → ℝ)
    (h : V → ℝ) (P : Finset V) (p s : SpinConfig V) :
    Tendsto (fun t => disorderedSpinNormalized
      (disorderedIsingWeight src dst J (hardPinField h P p t)) s) atTop
      (𝓝 (disorderedSpinNormalized (hardPinWeight src dst J h P p) s)) := by
  have hw := tendsto_scaled_hardPinWeight src dst J h P p
  have hZ := tendsto_finsetSum Finset.univ (fun r _ => hw r)
  have hlim := (hw s).div hZ (hardPinWeight_sum_pos src dst J h P p).ne'
  refine hlim.congr' (Eventually.of_forall fun t => ?_)
  rw [Pi.div_apply, ← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  rfl

/-- Covariance converges for any two fixed observables on the finite cube. -/
theorem tendsto_disorderedLawCov_hardPinWeight (src dst : E → V) (J : E → ℝ)
    (h : V → ℝ) (P : Finset V) (p : SpinConfig V) (F G : SpinConfig V → ℝ) :
    Tendsto (fun t => disorderedLawCov (disorderedSpinNormalized
      (disorderedIsingWeight src dst J (hardPinField h P p t))) F G) atTop
      (𝓝 (disorderedLawCov (disorderedSpinNormalized (hardPinWeight src dst J h P p)) F G)) := by
  have hm (f : SpinConfig V → ℝ) :
      Tendsto (fun t => disorderedLawMean (disorderedSpinNormalized
        (disorderedIsingWeight src dst J (hardPinField h P p t))) f) atTop
        (𝓝 (disorderedLawMean (disorderedSpinNormalized (hardPinWeight src dst J h P p)) f)) :=
    tendsto_finsetSum Finset.univ fun s _ =>
      (tendsto_disorderedSpinNormalized_hardPinWeight src dst J h P p s).mul_const (f s)
  exact (hm fun s => F s * G s).sub ((hm F).mul (hm G))

end Pinning

variable [Nonempty V] [Fintype E]

/-- The field derivative is nonnegative by the monotone coupling of spin laws. -/
theorem disorderedIsingSpinCov_nonneg (src dst : E → V) (J : E → ℝ) (h : V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (x y : V) :
    0 ≤ disorderedIsingSpinCov src dst J h x y := by
  apply (disorderedDSSMagnetization_hasDerivAt src dst J h x y).nonneg_of_monotone
  intro a b hab
  apply disorderedIsingSpinMean_order src dst J _ _ hJ _ x
  intro i
  unfold disorderedDSSFieldToggle
  apply add_le_add le_rfl
  split
  · exact hab
  · exact le_rfl

/-- Spin covariance stays nonnegative under any consistent pins and signed fields. -/
theorem disorderedLawCov_hardPinWeight_nonneg (src dst : E → V) (J : E → ℝ) (h : V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (P : Finset V) (p : SpinConfig V) (x y : V) :
    0 ≤ disorderedLawCov (disorderedSpinNormalized (hardPinWeight src dst J h P p))
      (fun s => spin (s x)) (fun s => spin (s y)) := by
  apply ge_of_tendsto (tendsto_disorderedLawCov_hardPinWeight src dst J h P p _ _)
  exact Eventually.of_forall fun t =>
    disorderedIsingSpinCov_nonneg src dst J (hardPinField h P p t) hJ x y

/-- Factor-one DSS comparison for hard pins, including coincident or pinned sites. -/
theorem abs_disorderedLawCov_hardPinWeight_le (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (src dst : E → V) (J : E → ℝ) (h : V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (P : Finset V) (p : SpinConfig V) (x y : V) :
    |disorderedLawCov (disorderedSpinNormalized (hardPinWeight src dst J h P p))
      (fun s => spin (s x)) (fun s => spin (s y))| ≤ disorderedIsingZeroTwoPoint src dst J x y := by
  rw [abs_of_nonneg (disorderedLawCov_hardPinWeight_nonneg src dst J h hJ P p x y)]
  apply le_of_tendsto (tendsto_disorderedLawCov_hardPinWeight src dst J h P p _ _)
  exact Eventually.of_forall fun t =>
    disorderedFiniteDSS_of_standard_single_site hDSS V E src dst J hJ (hardPinField h P p t) x y

end TFIMCKG
