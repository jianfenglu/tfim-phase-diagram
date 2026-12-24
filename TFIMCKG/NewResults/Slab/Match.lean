module

public import TFIMCKG.NewResults.Slab.Join

/-!
# Matching the two colors in a bond covariance

A red pair and a blue pair may be matched to the two target vertices
in either order. Only one color order and one matching can contribute
at any fixed coloring. Keeping the sum over both is convenient when
the colors at the terminals are themselves variable.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (s d : E → V) {J : E → ℝ}

/-- First-replica correlation, restricted to one specified color. -/
def replicaPair (J : E → ℝ) (c : SpinConfig V) (h : Bool) (a b : V) : ℝ :=
  if c a = h ∧ c b = h then
    disorderedIsingZeroTwoPoint s d (replicaCoupling s d J c) a b else 0

theorem replicaPair_mem_unit (hJ : ∀ e, 0 ≤ J e) (c : SpinConfig V) (h : Bool) (a b : V) :
    replicaPair s d J c h a b ∈ Set.Icc (0:ℝ) 1 := by
  rw [replicaPair]
  split
  · exact disorderedIsingZeroTwoPoint_mem_unit s d (replicaCoupling_nonneg s d hJ c) a b
  · exact Set.left_mem_Icc.mpr zero_le_one

theorem replicaPair_mono {P : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (hle : ∀ e, J e ≤ P e)
    (c : SpinConfig V) (h : Bool) (a b : V) :
    replicaPair s d J c h a b ≤ replicaPair s d P c h a b := by
  simp only [replicaPair]
  split
  · apply disorderedIsingZeroTwoPoint_mono s d (replicaCoupling_nonneg s d hJ c)
    intro e
    simp only [replicaCoupling]
    split
    · exact mul_le_mul_of_nonneg_left (hle e) (by norm_num)
    · exact le_rfl
  · exact le_rfl

theorem replicaPair_comm (J : E → ℝ) (c : SpinConfig V) (h : Bool) (a b : V) :
    replicaPair s d J c h a b = replicaPair s d J c h b a := by
  simp only [replicaPair, and_comm (a := c a = h) (b := c b = h),
    disorderedIsingZeroTwoPoint_comm s d _ a b]

/-- No orientation interaction connects opposite colors. Flip the entire
first color, with its coupling unchanged, to cancel the signed moment. -/
theorem disorderedIsingZeroTwoPoint_replica_zero (J : E → ℝ) (c : SpinConfig V)
    {a b : V} (hab : c a ≠ c b) :
    disorderedIsingZeroTwoPoint s d (replicaCoupling s d J c) a b = 0 := by
  let f (z : SpinConfig V) (i : V) := if c i = c a then !(z i) else z i
  have hi : Function.Involutive f := by
    intro z
    funext i
    unfold f
    split <;> simp
  let W := fkSpinWeight s d (replicaCoupling s d J c)
  have hw (z) : W (f z) = W z := by
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : c (s e) = c (d e)
    · by_cases hx : c (d e) = c a
      · cases h₁ : z (s e) <;> cases h₂ : z (d e) <;>
          simp [f,he,hx,h₁,h₂,spin]
      · simp only [f,he,ite_eq_right hx]
    · simp [replicaCoupling,he]
  let F (z : SpinConfig V) := W z * (spin (z a) * spin (z b))
  have hf (z) : F (f z) = -F z := by
    unfold F
    rw [hw]
    cases h : z a <;> cases hb : z b <;> simp [f,h,hb,hab.symm,spin]
  have ht : ∑ z, F (f z) = ∑ z, F z := Equiv.sum_comp (hi.toPerm f) F
  simp only [hf, Finset.sum_neg_distrib] at ht
  have hz : ∑ z, F z = 0 := by linarith
  rw [disorderedIsingZeroTwoPoint_eq_mean]
  simp only [disorderedLawMean, disorderedSpinNormalized, div_mul_eq_mul_div, ← Finset.sum_div]
  exact (congrArg (· / ∑ z, W z) hz).trans (zero_div _)

theorem replicaPair_left (J : E → ℝ) (c : SpinConfig V) (a b : V) :
    replicaPair s d J c (c a) a b =
      disorderedIsingZeroTwoPoint s d (replicaCoupling s d J c) a b := by
  by_cases h : c a = c b
  · exact ite_eq_left ⟨rfl,h.symm⟩
  · rw [replicaPair,ite_eq_right (fun hf => h hf.2.symm),
      disorderedIsingZeroTwoPoint_replica_zero s d J c h]

def replicaMatch (J : E → ℝ) (c : SpinConfig V) (h : Bool) (a b x y : V) : ℝ :=
  replicaPair s d J c h a x * replicaPair s d J c (!h) b y +
  replicaPair s d J c h a y * replicaPair s d J c (!h) b x

theorem isingPairCov_match (J : E → ℝ) (a b x y : V) :
    isingPairCov s d J a b x y * (∑ z, fkSpinWeight s d J z) ^ 2 =
      2 * ∑ c : SpinConfig V, replicaMass s d J c * ∑ h : Bool, replicaMatch s d J c h a b x y := by
  rw [isingPairCov, disorderedLawCov_mul_sq_eq_replicaMass]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun c _ => ?_)
  cases h₁ : c a <;> cases h₂ : c b <;> cases h₃ : c x <;> cases h₄ : c y <;>
    simp [replicaMatch, replicaPair, h₁,h₂,h₃,h₄]

theorem replicaPair_zero (J : E → ℝ) (c : SpinConfig V) (h : Bool) (a b : V)
    (ha : c a ≠ h) : replicaPair s d J c h a b = 0 :=
  ite_eq_right fun he => ha he.1

theorem replicaMatch_nonneg (hJ : ∀ e, 0 ≤ J e) (c : SpinConfig V) (h : Bool)
    (a b x y : V) : 0 ≤ replicaMatch s d J c h a b x y :=
  add_nonneg (mul_nonneg (replicaPair_mem_unit s d hJ c h a x).1
    (replicaPair_mem_unit s d hJ c (!h) b y).1)
    (mul_nonneg (replicaPair_mem_unit s d hJ c h a y).1
    (replicaPair_mem_unit s d hJ c (!h) b x).1)

end TFIMCKG
