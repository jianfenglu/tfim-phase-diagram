module

public import TFIMCKG.DisorderedIsingBoundaryResponse
import TFIMCKG.ExteriorWeylBasis

/-!
# Two replicas of a finite zero-field Ising law

Appendix L.1.2, p. 153, L5705–L5707. The XOR of the replicas records
disagreement. At a fixed color configuration only equal-color bonds remain.
Exchanging orientations on one color between independent copies factors
the four-spin moment into the two correlations of the matching color pairs.
The finite identity holds for signed couplings.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {V E : Type}

/-- Couplings of the first replica at fixed disagreement colors. -/
def replicaCoupling (src dst : E → V) (J : E → ℝ) (c : SpinConfig V) (e : E) : ℝ :=
  if c (src e) = c (dst e) then 2 * J e else 0

private theorem replica_spin_product (c s : SpinConfig V) (i j : V) :
    spin (exteriorSpinXor c s i) * spin (exteriorSpinXor c s j) =
      if c i = c j then spin (s i) * spin (s j) else -(spin (s i) * spin (s j)) := by
  unfold exteriorSpinXor
  cases c i <;> cases c j <;>
    simp only [Bool.false_bne, Bool.true_bne, spin_not, mul_neg, neg_mul, neg_neg,
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]

private theorem replica_duplicate_term (c s : SpinConfig V) (a b x y : V) :
    (spin (s a) * spin (s b) -
      spin (exteriorSpinXor c s a) * spin (exteriorSpinXor c s b)) *
    (spin (s x) * spin (s y) -
      spin (exteriorSpinXor c s x) * spin (exteriorSpinXor c s y)) / 2 =
    if c a ≠ c b ∧ c x ≠ c y then
      2 * (spin (s a) * spin (s b) * (spin (s x) * spin (s y))) else 0 := by
  rw [replica_spin_product, replica_spin_product]
  by_cases hab : c a = c b <;> by_cases hxy : c x = c y <;> simp [hab, hxy]
  ring

private theorem fkSpinWeight_mul_xor [Fintype E] (src dst : E → V) (J : E → ℝ)
    (c s : SpinConfig V) :
    fkSpinWeight src dst J s * fkSpinWeight src dst J (exteriorSpinXor c s) =
      fkSpinWeight src dst (replicaCoupling src dst J c) s := by
  unfold fkSpinWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Real.exp_add, mul_assoc, mul_assoc, replica_spin_product, replicaCoupling]
  apply congrArg Real.exp
  split <;> ring

variable [Fintype V] [DecidableEq V] [Fintype E] (src dst : E → V) (J : E → ℝ)

/-- The unnormalized mass of a color configuration, summing all orientations. -/
def replicaMass (src dst : E → V) (J : E → ℝ) (c : SpinConfig V) : ℝ :=
  ∑ s, fkSpinWeight src dst (replicaCoupling src dst J c) s

private theorem sum_fkSpinWeight_pos : 0 < ∑ s, fkSpinWeight src dst J s :=
  disorderedSpinNormalized_den_pos _ fun _ => Finset.prod_pos fun _ _ => Real.exp_pos _

theorem replicaMass_pos (c : SpinConfig V) : 0 < replicaMass src dst J c :=
  sum_fkSpinWeight_pos src dst (replicaCoupling src dst J c)

/-- For each first replica, XOR bijects the second replica with the colors. -/
private theorem sum_replica_weight (F : SpinConfig V → SpinConfig V → ℝ) :
    (∑ s, ∑ t, fkSpinWeight src dst J s * fkSpinWeight src dst J t * F s t) =
      ∑ c, ∑ s, fkSpinWeight src dst (replicaCoupling src dst J c) s *
        F s (exteriorSpinXor c s) := by
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hinv : Function.Involutive (fun c => exteriorSpinXor c s) :=
    fun c => ((exterior_spin_xor_relation _ c s).mpr rfl).symm
  refine Fintype.sum_equiv (hinv.toPerm _) _ _ fun c => ?_
  rw [← fkSpinWeight_mul_xor]
  rfl

theorem sum_replicaMass :
    (∑ c, replicaMass src dst J c) = (∑ s, fkSpinWeight src dst J s) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  simpa only [mul_one, replicaMass] using (sum_replica_weight src dst J fun _ _ => 1).symm

private theorem disorderedLawCov_duplicate (W F G : SpinConfig V → ℝ) (hZ : (∑ s, W s) ≠ 0) :
    disorderedLawCov (disorderedSpinNormalized W) F G * (∑ s, W s) ^ 2 =
      ∑ s, ∑ t, W s * W t * ((F s - F t) * (G s - G t) / 2) := by
  let M (H : SpinConfig V → ℝ) := ∑ s, W s * H s
  let Z := ∑ s, W s
  let FG := fun s => F s * G s
  calc
    _ = (M FG * Z + Z * M FG - M F * M G - M G * M F) / 2 := by
      simp only [disorderedLawCov, disorderedLawMean, disorderedSpinNormalized,
        div_mul_eq_mul_div, ← Finset.sum_div, M, Z, FG]
      field_simp
      ring
    _ = _ := by
      simp only [M, Z, FG, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      ring

/-- A coupled edge is either retained or exchanged as a whole. -/
private theorem replica_weight_exchange (c : SpinConfig V) (d : Bool) (s t : SpinConfig V) :
    let R := Finset.univ.filter fun i => c i = d
    let W := fkSpinWeight src dst (replicaCoupling src dst J c)
    W s * W t = W (R.piecewise s t) * W (R.piecewise t s) := by
  intro R W
  simp only [W, fkSpinWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : c (src e) = c (dst e)
  · simp only [R, Finset.piecewise, Finset.mem_filter, Finset.mem_univ, true_and, he]
    split
    · rfl
    · exact mul_comm _ _
  · simp only [replicaCoupling, ite_eq_right he, zero_mul]

/-- Pair an orientation sample with a second copy. Keeping the color of
`a` and exchanging the rest puts each matched pair in a separate copy. -/
private theorem replica_split (c : SpinConfig V) (a b x y : V)
    (hab : c a ≠ c b) (hax : c a = c x) (hay : c a ≠ c y) :
    let W := fkSpinWeight src dst (replicaCoupling src dst J c)
    (∑ s, W s * (spin (s a) * spin (s b) * (spin (s x) * spin (s y)))) *
        replicaMass src dst J c =
      (∑ s, W s * (spin (s a) * spin (s x))) * (∑ t, W t * (spin (t b) * spin (t y))) := by
  intro W
  let R := Finset.univ.filter fun i => c i = c a
  let T := fun p : SpinConfig V × SpinConfig V => (R.piecewise p.1 p.2, R.piecewise p.2 p.1)
  have hinv : Function.Involutive T := by
    intro p
    simp only [T, Finset.piecewise_idem_left, Finset.piecewise_idem_right, Finset.piecewise_same]
  rw [replicaMass, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (hinv.toPerm _) _ _ ?_
  rintro ⟨s,t⟩
  change W s * _ * W t = W (R.piecewise s t) * (spin (R.piecewise s t a) *
    spin (R.piecewise s t x)) * (W (R.piecewise t s) * (spin (R.piecewise t s b) *
      spin (R.piecewise t s y)))
  have hx : W s * W t = W (R.piecewise s t) * W (R.piecewise t s) :=
    replica_weight_exchange src dst J c (c a) s t
  rw [mul_mul_mul_comm (W (R.piecewise s t)), ← hx]
  simp only [R, Finset.piecewise, Finset.mem_filter, Finset.mem_univ, true_and,
    hax.symm, hab.symm, hay.symm, ite_true, ite_false]
  ac_rfl

private theorem replica_matching (c : SpinConfig V) (a b x y : V)
    (hab : c a ≠ c b) (hax : c a = c x) (hay : c a ≠ c y) :
    let K := replicaCoupling src dst J c
    let G := disorderedIsingZeroTwoPoint src dst K
    (∑ s, fkSpinWeight src dst K s * (spin (s a) * spin (s b) * (spin (s x) * spin (s y)))) =
      replicaMass src dst J c * (G a x * G b y) := by
  intro K G
  have hZ := (replicaMass_pos src dst J c).ne'
  have h := replica_split src dst J c a b x y hab hax hay
  simp only [G, disorderedIsingZeroTwoPoint, disorderedIsingMean, disorderedLawMean,
    disorderedSpinNormalized, disorderedIsingWeight, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one, div_mul_eq_mul_div, ← Finset.sum_div]
  unfold replicaMass at hZ h ⊢
  unfold K
  field_simp
  simpa only [mul_assoc] using h

private theorem replica_matching_ite (c : SpinConfig V) (a b x y : V)
    (hab : c a ≠ c b) (hxy : c x ≠ c y) :
    let K := replicaCoupling src dst J c
    let G := disorderedIsingZeroTwoPoint src dst K
    (∑ s, fkSpinWeight src dst K s * (spin (s a) * spin (s b) * (spin (s x) * spin (s y)))) =
      replicaMass src dst J c *
        (if c a = c x then G a x * G b y else G a y * G b x) := by
  intro K G
  split
  next hax =>
    exact replica_matching src dst J c a b x y hab hax (hax ▸ hxy)
  next hax =>
    have hay : c a = c y := (Bool.eq_not_of_ne hax).trans (Bool.eq_not_of_ne hxy.symm).symm
    refine Eq.trans ?_ (replica_matching src dst J c a b y x hab hay hax)
    exact Finset.sum_congr rfl fun s _ => by rw [mul_comm (spin (s x)) (spin (s y))]

/-- The covariance of two spin products times the squared partition function
is twice the matching contribution of all color classes. The vertices need
not be distinct, and the graph may have loops or parallel edges. -/
theorem disorderedLawCov_mul_sq_eq_replicaMass (a b x y : V) :
    let G := fun c => disorderedIsingZeroTwoPoint src dst (replicaCoupling src dst J c)
    disorderedLawCov (disorderedSpinNormalized (fkSpinWeight src dst J))
      (fun s => spin (s a) * spin (s b)) (fun s => spin (s x) * spin (s y)) *
        (∑ s, fkSpinWeight src dst J s) ^ 2 =
      2 * ∑ c : SpinConfig V, if c a ≠ c b ∧ c x ≠ c y then
        replicaMass src dst J c *
          (if c a = c x then G c a x * G c b y else G c a y * G c b x)
        else 0 := by
  intro G
  rw [disorderedLawCov_duplicate _ _ _ (sum_fkSpinWeight_pos src dst J).ne',
    sum_replica_weight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [replica_duplicate_term]
  by_cases h : c a ≠ c b ∧ c x ≠ c y
  · simp only [ite_eq_left h]
    rw [← replica_matching_ite src dst J c a b x y h.1 h.2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]

end TFIMCKG
