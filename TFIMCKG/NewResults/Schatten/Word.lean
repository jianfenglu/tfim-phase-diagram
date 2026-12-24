module

public import TFIMCKG.NewResults.Schatten.Holder

/-! Products of short segments as in L5810–5817. The matrices in the
list are in multiplication order, from last segment to first. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}

def signedSegmentProduct (X : Matrix n n ℂ) (J : List (Matrix n n ℂ)) : Matrix n n ℂ :=
  (J.map (X * ·)).prod

private theorem word_factor_product (hm : 0 < m) (X : Matrix n n ℂ) (J : List (Matrix n n ℂ))
    {M : ℝ} (hx : schattenEven m X ≤ M) :
    ((J.map (X * ·)).map (schattenEven m)).prod ≤ M^J.length * (J.map (‖·‖)).prod := by
  have hM := (schattenEven_nonneg _ _).trans hx
  induction J with
  | nil => simp
  | cons A J ih =>
    rw [List.length_cons, List.map_cons, List.map_cons, List.map_cons, List.prod_cons,
      List.prod_cons, pow_succ]
    have h := (schattenEven_mul_right_le hm X A).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg A))
    refine (mul_le_mul h ih ?_ (by positivity)).trans_eq (by ring)
    apply List.prod_nonneg
    intro x h
    obtain ⟨Y,_,rfl⟩ := List.mem_map.mp h
    exact schattenEven_nonneg _ _

theorem signedSegmentProduct_le (hm : 0 < m) (X : Matrix n n ℂ) (J : List (Matrix n n ℂ))
    (hj : J.length = m) {M : ℝ} (hx : schattenEven m X ≤ M) :
    ‖gaussianVectorizeEquiv n (signedSegmentProduct X J)‖ ≤ M^m * (J.map (‖·‖)).prod := by
  apply (schattenEven_holder_list hm (J.map (X * ·)) (by simpa)).trans
  simpa only [hj] using word_factor_product hm X J hx

private theorem segment_insert_le (hm : 0 < m) (X Y : Matrix n n ℂ)
    (L R : List (Matrix n n ℂ)) (hl : L.length + (R.length+1) = m)
    (A : Matrix n n ℂ) {E M : ℝ} (hx : schattenEven m X ≤ M)
    (hy : schattenEven m Y ≤ M) (hd : schattenEven m (X-Y) ≤ E) :
    ‖gaussianVectorizeEquiv n
      (signedSegmentProduct Y L * ((X-Y)*A) * signedSegmentProduct X R)‖ ≤
      E * M^(m-1) * ((L ++ A::R).map (‖·‖)).prod := by
  let p := L.map (Y * ·)
  let q := R.map (X * ·)
  let u := (X-Y)*A
  have ht : (p ++ u::q).length = m := by simp [p,q,hl]
  have h := schattenEven_holder_list hm _ ht
  rw [List.prod_append, List.prod_cons, ← mul_assoc, List.map_append, List.map_cons,
    List.prod_append, List.prod_cons] at h
  apply h.trans
  have he := (schattenEven_mul_right_le hm (X-Y) A).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have h0 (w : List (Matrix n n ℂ)) : 0 ≤ (w.map (schattenEven m)).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨Z,_,rfl⟩ := List.mem_map.mp hx
    exact schattenEven_nonneg _ _
  have ht' := mul_le_mul he (word_factor_product hm X R hx) (h0 q)
    ((schattenEven_nonneg _ _).trans he)
  have hu := word_factor_product hm Y L hy
  apply (mul_le_mul hu ht' (mul_nonneg (schattenEven_nonneg _ _) (h0 q))
    ((h0 p).trans hu)).trans_eq
  rw [show m - 1 = L.length + R.length by omega, pow_add, List.map_append, List.map_cons,
    List.prod_append, List.prod_cons]
  ring

private theorem segment_telescope (hm : 0 < m) (X Y : Matrix n n ℂ)
    (L R : List (Matrix n n ℂ)) (hl : L.length + R.length = m)
    {E M : ℝ} (hx : schattenEven m X ≤ M)
    (hy : schattenEven m Y ≤ M) (hd : schattenEven m (X-Y) ≤ E) :
    ‖gaussianVectorizeEquiv n
      (signedSegmentProduct Y L * signedSegmentProduct X R - signedSegmentProduct Y (L ++ R))‖ ≤
      (R.length : ℝ) * (E * M^(m-1) * ((L ++ R).map (‖·‖)).prod) := by
  induction R generalizing L with
  | nil => simp [signedSegmentProduct]
  | cons A R ih =>
    have h := ih (L ++ [A]) (by simp at hl ⊢; omega)
    rw [List.append_assoc, List.singleton_append] at h
    have he : signedSegmentProduct Y L * signedSegmentProduct X (A::R) =
        signedSegmentProduct Y L * ((X-Y)*A) * signedSegmentProduct X R +
          signedSegmentProduct Y (L ++ [A]) * signedSegmentProduct X R := by
      simp only [signedSegmentProduct, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, sub_mul, mul_sub, mul_assoc]
      abel
    rw [he, add_sub_assoc, map_add, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm ((R.length : ℝ) * _)]
    exact (norm_add_le _ _).trans (add_le_add (segment_insert_le hm X Y L R hl A hx hy hd) h)

theorem signedSegmentProduct_difference (hm : 0 < m) (X Y : Matrix n n ℂ)
    (J : List (Matrix n n ℂ)) (hj : J.length = m)
    {E M : ℝ} (hx : schattenEven m X ≤ M)
    (hy : schattenEven m Y ≤ M) (hd : schattenEven m (X-Y) ≤ E) :
    ‖gaussianVectorizeEquiv n (signedSegmentProduct X J - signedSegmentProduct Y J)‖ ≤
      (m : ℝ) * (E * M^(m-1) * (J.map (‖·‖)).prod) := by
  simpa [signedSegmentProduct, hj] using
    segment_telescope hm X Y [] J (by simpa) hx hy hd

theorem signedSegmentProduct_one (X : Matrix n n ℂ) (k : ℕ) :
    signedSegmentProduct X (List.replicate k 1) = X^k := by
  simp [signedSegmentProduct]

/-- Difference estimate for arbitrary m-th powers, with no normality
assumption on the regional replacement. -/
theorem schattenEven_power_lipschitz [Nonempty n] (hm : 0 < m)
    (X Y : Matrix n n ℂ) {E M : ℝ} (hx : schattenEven m X ≤ M)
    (hy : schattenEven m Y ≤ M) (hd : schattenEven m (X-Y) ≤ E) :
    ‖gaussianVectorizeEquiv n (X^m - Y^m)‖ ≤ (m : ℝ) * (E * M^(m-1)) := by
  simpa [signedSegmentProduct_one] using
    signedSegmentProduct_difference hm X Y (List.replicate m 1) (by simp) hx hy hd

end TFIMCKG
