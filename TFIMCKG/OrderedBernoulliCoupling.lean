module

public import TFIMCKG.OrderedPoissonRates

/-! A genuine finite product coupling, including stability of weighted
expectations for square-integrable weights. FK cluster fugacity is not
treated as a uniformly bounded mesh observable. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def bernoulliBitMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def commonBernoulliPairMass (p q : ℝ) : Bool × Bool → ℝ
  | (false,false) => 1-max p q
  | (false,true) => max (q-p) 0
  | (true,false) => max (p-q) 0
  | (true,true) => min p q

theorem commonBernoulliPairMass_nonneg {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (b : Bool × Bool) : 0 ≤ commonBernoulliPairMass p q b := by
  rcases b with ⟨b,c⟩
  cases b <;> cases c <;> simp [commonBernoulliPairMass,hp.1,hp.2,hq.1,hq.2]

theorem commonBernoulliPairMass_marginal_left (p q : ℝ) (b : Bool) :
    ∑ c : Bool, commonBernoulliPairMass p q (b,c) = bernoulliBitMass p b := by
  rcases le_total p q with h|h <;> cases b
  · simp [commonBernoulliPairMass,bernoulliBitMass,max_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  · simp [commonBernoulliPairMass,bernoulliBitMass,min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
  · simp [commonBernoulliPairMass,bernoulliBitMass,max_eq_left h,max_eq_right (sub_nonpos.mpr h)]
  · simp [commonBernoulliPairMass,bernoulliBitMass,min_eq_right h,max_eq_left (sub_nonneg.mpr h)]

theorem commonBernoulliPairMass_marginal_right (p q : ℝ) (c : Bool) :
    ∑ b : Bool, commonBernoulliPairMass p q (b,c) = bernoulliBitMass q c := by
  rcases le_total p q with h|h <;> cases c
  · simp [commonBernoulliPairMass,bernoulliBitMass,max_eq_right h,max_eq_right (sub_nonpos.mpr h)]
  · simp [commonBernoulliPairMass,bernoulliBitMass,min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
  · simp [commonBernoulliPairMass,bernoulliBitMass,max_eq_left h,max_eq_left (sub_nonneg.mpr h)]
  · simp [commonBernoulliPairMass,bernoulliBitMass,min_eq_right h,max_eq_right (sub_nonpos.mpr h)]

theorem commonBernoulliPairMass_mismatch (p q : ℝ) :
    ∑ b : Bool × Bool, (if b.1 ≠ b.2 then commonBernoulliPairMass p q b else 0) = |p-q| := by
  rw [Fintype.sum_prod_type]
  rcases le_total p q with h|h
  · simp [commonBernoulliPairMass,abs_of_nonpos (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
  · simp [commonBernoulliPairMass,abs_of_nonneg (sub_nonneg.mpr h),
      max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]

section Prod
variable {I : Type*} [Fintype I]

def bernoulliProductMass (p : I → ℝ) (a : I → Bool) : ℝ :=
  ∏ i, bernoulliBitMass (p i) (a i)

def commonBernoulliProductMass (p q : I → ℝ) (a : I → Bool × Bool) : ℝ :=
  ∏ i, commonBernoulliPairMass (p i) (q i) (a i)

private theorem sum_prod_finite_independent {S : Type*} [Fintype S] (f : I → S → ℝ) :
    (∑ a : I → S, ∏ i, f i (a i)) = ∏ i, ∑ b : S, f i b := by
  simpa only [Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset (Finset.univ : Finset S) f)

private def splitBits (I : Type*) : (I → Bool × Bool) ≃ (I → Bool) × (I → Bool) where
  toFun a := (fun i => (a i).1,fun i => (a i).2)
  invFun a i := (a.1 i,a.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem commonBernoulliProduct_mean_left (p q : I → ℝ) (F : (I → Bool) → ℝ) :
    (∑ a : I → Bool × Bool, commonBernoulliProductMass p q a * F (fun i => (a i).1)) =
      ∑ b : I → Bool, bernoulliProductMass p b * F b := by
  calc
    _ = ∑ z : (I → Bool) × (I → Bool), commonBernoulliProductMass p q ((splitBits I).symm z) * F z.1 := by
      exact Fintype.sum_equiv (splitBits I) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      change (∑ a : I → Bool, commonBernoulliProductMass p q ((splitBits I).symm (b,a)) * F b) = _
      rw [← Finset.sum_mul]
      congr 1
      dsimp only [commonBernoulliProductMass,splitBits,Equiv.symm_mk,Equiv.coe_fn_mk,bernoulliProductMass]
      rw [sum_prod_finite_independent (fun i c => commonBernoulliPairMass (p i) (q i) (b i,c))]
      simp_rw [commonBernoulliPairMass_marginal_left]

private theorem commonBernoulliProduct_mean_right (p q : I → ℝ) (F : (I → Bool) → ℝ) :
    (∑ a : I → Bool × Bool, commonBernoulliProductMass p q a * F (fun i => (a i).2)) =
      ∑ b : I → Bool, bernoulliProductMass q b * F b := by
  calc
    _ = ∑ z : (I → Bool) × (I → Bool), commonBernoulliProductMass p q ((splitBits I).symm z) * F z.2 := by
      exact Fintype.sum_equiv (splitBits I) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      change (∑ a : I → Bool, commonBernoulliProductMass p q ((splitBits I).symm (a,b)) * F b) = _
      rw [← Finset.sum_mul]
      congr 1
      dsimp only [commonBernoulliProductMass,splitBits,Equiv.symm_mk,Equiv.coe_fn_mk,bernoulliProductMass]
      rw [sum_prod_finite_independent (fun i c => commonBernoulliPairMass (p i) (q i) (c,b i))]
      simp_rw [commonBernoulliPairMass_marginal_right]

private theorem commonBernoulliProduct_one_mismatch (p q : I → ℝ) (e : I) :
    ∑ a : I → Bool × Bool, (if (a e).1 ≠ (a e).2 then commonBernoulliProductMass p q a else 0) =
      |p e-q e| := by
  let f (i : I) (b : Bool × Bool) :=
    if i = e then (if b.1 ≠ b.2 then commonBernoulliPairMass (p i) (q i) b else 0)
      else commonBernoulliPairMass (p i) (q i) b
  have hprod (a : I → Bool × Bool) :
      (if (a e).1 ≠ (a e).2 then commonBernoulliProductMass p q a else 0) = ∏ i, f i (a i) := by
    unfold commonBernoulliProductMass
    by_cases h : (a e).1 ≠ (a e).2
    · rw [ite_eq_left h]
      exact Finset.prod_congr rfl (fun i _ => by
        by_cases hi : i=e <;> simp [f,hi,h])
    · rw [ite_eq_right h]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [f,h])
  simp_rw [hprod]
  rw [sum_prod_finite_independent, Finset.prod_eq_single e]
  · simpa [f] using commonBernoulliPairMass_mismatch (p e) (q e)
  · intro i _ hi
    simp only [f,ite_eq_right hi]
    rw [Fintype.sum_prod_type]
    simp_rw [commonBernoulliPairMass_marginal_left]
    simp [bernoulliBitMass]
  · simp

theorem commonBernoulliProduct_mismatch_le (p q : I → ℝ)
    (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1) :
    (∑ a : I → Bool × Bool,
      if (fun i => (a i).1) ≠ (fun i => (a i).2) then commonBernoulliProductMass p q a else 0) ≤
      ∑ e, |p e-q e| := by
  simp_rw [← commonBernoulliProduct_one_mismatch p q]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  have ha : 0 ≤ commonBernoulliProductMass p q a :=
    Finset.prod_nonneg fun i _ => commonBernoulliPairMass_nonneg (hp i) (hq i) (a i)
  by_cases h : (fun i => (a i).1) = (fun i => (a i).2)
  · rw [ite_eq_right (not_not.mpr h)]
    exact Finset.sum_nonneg fun i _ => by split_ifs; exact ha; exact le_rfl
  · rw [ite_eq_left h]
    have he : ∃ e, (a e).1 ≠ (a e).2 := by
      by_contra hg
      push Not at hg
      exact h (funext hg)
    obtain ⟨e,he⟩ := he
    simpa only [ite_eq_left he] using
      (Finset.single_le_sum (f := fun i => if (a i).1 ≠ (a i).2 then commonBernoulliProductMass p q a else 0)
        (fun _ _ => by split_ifs; exact ha; exact le_rfl) (Finset.mem_univ e))

/-- Weighted product-occupancy comparison. The square moment on each
side can stay bounded even though the weight has a growing supremum. -/
theorem bernoulliProduct_weighted_comparison (p q : I → ℝ)
    (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1)
    (F : (I → Bool) → ℝ) :
    |(∑ a, bernoulliProductMass p a * F a) - ∑ a, bernoulliProductMass q a * F a| ≤
      Real.sqrt (∑ e, |p e-q e|) *
        (Real.sqrt (∑ a, bernoulliProductMass p a * (F a)^2) +
         Real.sqrt (∑ a, bernoulliProductMass q a * (F a)^2)) := by
  let w := commonBernoulliProductMass p q
  let L := fun a : I → Bool × Bool => fun i => (a i).1
  let R := fun a : I → Bool × Bool => fun i => (a i).2
  let A := fun a : I → Bool × Bool => if L a ≠ R a then w a else 0
  have hw (a : I → Bool × Bool) : 0 ≤ w a :=
    Finset.prod_nonneg (fun e _ => commonBernoulliPairMass_nonneg (hp e) (hq e) (a e))
  have hA (a : I → Bool × Bool) : 0 ≤ A a := by unfold A; split_ifs; exact hw _; exact le_rfl
  have hAct (B : (I → Bool × Bool) → ℝ) :
      (∑ a, A a * |B a|) ≤ Real.sqrt (∑ a, A a) * Real.sqrt (∑ a, w a * (B a)^2) := by
    have hs := Real.sum_sqrt_mul_sqrt_le Finset.univ hA (fun a => mul_nonneg (hw a) (sq_nonneg (B a)))
    apply le_trans _ hs
    apply Finset.sum_le_sum
    intro a _
    dsimp [A]
    by_cases h : L a ≠ R a
    · rw [ite_eq_left h,Real.sqrt_mul (hw a),Real.sqrt_sq_eq_abs,
        ← mul_assoc, Real.mul_self_sqrt (hw a)]
    · simp [h]
  rw [← commonBernoulliProduct_mean_left p q F,← commonBernoulliProduct_mean_right p q F,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a, (A a * |F (L a)| + A a * |F (R a)|) := by
      apply le_trans (Finset.abs_sum_le_sum_abs ..)
      apply Finset.sum_le_sum
      intro a _
      change |w a * F (L a) - w a * F (R a)| ≤ _
      by_cases h : L a ≠ R a
      · rw [← mul_sub,abs_mul,abs_of_nonneg (hw a),show A a = w a by simp [A,h],← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hw a)
      · simp [A,not_not.mp h]
    _ ≤ Real.sqrt (∑ a, A a) *
        (Real.sqrt (∑ a, w a * (F (L a))^2) + Real.sqrt (∑ a, w a * (F (R a))^2)) := by
      rw [Finset.sum_add_distrib,mul_add]
      exact add_le_add (hAct (F ∘ L)) (hAct (F ∘ R))
    _ ≤ _ := by
      have hL := commonBernoulliProduct_mean_left p q (fun b => (F b)^2)
      have hR := commonBernoulliProduct_mean_right p q (fun b => (F b)^2)
      change (∑ a, w a * (F (L a))^2) = _ at hL
      change (∑ a, w a * (F (R a))^2) = _ at hR
      rw [hL,hR]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (commonBernoulliProduct_mismatch_le p q hp hq))
        (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end Prod
end TFIMCKG
