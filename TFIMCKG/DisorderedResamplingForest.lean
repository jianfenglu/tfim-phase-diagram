module
public import TFIMCKG.DisorderedResamplingSurvival
public import TFIMCKG.DisorderedPathBridgeProduct
/-! The exact k-ancestor Galton–Watson law, with the expectation
and exponential population bound used in stopped resampling. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

abbrev DisorderedGWForest (b d k : ℕ) := Fin k→DisorderedGWTree b d

def disorderedGWForestWeight (b d k : ℕ) (p : ℝ) (w : DisorderedGWForest b d k) : ℝ :=
  ∏ i,disorderedGWWeight b p d (w i)

def disorderedGWForestTotal (b d k : ℕ) (w : DisorderedGWForest b d k) : ℕ :=
  ∑ i,disorderedGWTotal b d (w i)

def disorderedGWForestLast (b d k : ℕ) (w : DisorderedGWForest b d k) : ℕ :=
  ∑ i,disorderedGWLast b d (w i)

theorem disorderedGWForestWeight_nonneg (b d k : ℕ) (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (w : DisorderedGWForest b d k) : 0≤disorderedGWForestWeight b d k p w :=
  Finset.prod_nonneg (fun i _=>disorderedGWWeight_nonneg b p hp hp1 d (w i))

theorem disorderedGWForestWeight_sum (b d k : ℕ) (p : ℝ) :
    ∑ w,disorderedGWForestWeight b d k p w=1 := by
  unfold disorderedGWForestWeight
  exact (disordered_finiteProduct_sum (fun (_:Fin k)=>disorderedGWWeight b p d)).trans
    (by simp [disorderedGWWeight_sum])

theorem disorderedGWForestTotal_moment (b d k : ℕ) (p z : ℝ) :
    (∑ w,disorderedGWForestWeight b d k p w*z^(disorderedGWForestTotal b d k w)) =
      (disorderedGWTotalPGF b p z d)^k := by
  unfold disorderedGWForestWeight disorderedGWForestTotal
  simp_rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  exact (disordered_finiteProduct_sum (fun (_:Fin k) w=>disorderedGWWeight b p d w*z^(disorderedGWTotal b d w))).trans
    (by simp [disorderedGWTotalPGF])

theorem disorderedGWForestLast_moment (b d k : ℕ) (p z : ℝ) :
    (∑ w,disorderedGWForestWeight b d k p w*z^(disorderedGWForestLast b d k w)) =
      (disorderedGWLastPGF b p z d)^k := by
  unfold disorderedGWForestWeight disorderedGWForestLast
  simp_rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  exact (disordered_finiteProduct_sum (fun (_:Fin k) w=>disorderedGWWeight b p d w*z^(disorderedGWLast b d w))).trans
    (by simp [disorderedGWLastPGF])

theorem disorderedGWForestLast_mean (b d k : ℕ) (p : ℝ) :
    (∑ w,disorderedGWForestWeight b d k p w*(disorderedGWForestLast b d k w:ℝ)) =
      (k:ℝ)*(p*(b:ℝ))^d := by
  have h (w : DisorderedGWForest b d k) :
      HasDerivAt (fun z : ℝ=>disorderedGWForestWeight b d k p w*z^(disorderedGWForestLast b d k w))
        (disorderedGWForestWeight b d k p w*(disorderedGWForestLast b d k w:ℝ)) 1 := by
    simpa using ((hasDerivAt_pow (disorderedGWForestLast b d k w) (1:ℝ)).const_mul
      (disorderedGWForestWeight b d k p w))
  have h₁ : HasDerivAt (fun z : ℝ=>∑ w,disorderedGWForestWeight b d k p w*z^(disorderedGWForestLast b d k w))
      (∑ w,disorderedGWForestWeight b d k p w*(disorderedGWForestLast b d k w:ℝ)) 1 :=
    HasDerivAt.fun_sum (fun w _=>h w)
  have h₂ : HasDerivAt (fun z : ℝ=>(disorderedGWLastPGF b p z d)^k) ((k:ℝ)*(p*(b:ℝ))^d) 1 := by
    simpa [disorderedGWLastPGF_one,Pi.pow_def] using (disorderedGWLastPGF_derivative b p d).pow k
  simp_rw [disorderedGWForestLast_moment] at h₁
  exact h₁.unique h₂

theorem disorderedGWForestLast_survival (b d k : ℕ) (p : ℝ) (hp : 0≤p) (hp1 : p≤1) :
    (∑ w∈Finset.univ.filter (fun w : DisorderedGWForest b d k=>0<disorderedGWForestLast b d k w),
      disorderedGWForestWeight b d k p w) ≤ (k:ℝ)*(p*(b:ℝ))^d := by
  rw [←disorderedGWForestLast_mean b d k p]
  refine (Finset.sum_le_sum (fun w hw=>?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun w _ _=>mul_nonneg (disorderedGWForestWeight_nonneg b d k p hp hp1 w) (by positivity)))
  have hw' : (1:ℝ)≤disorderedGWForestLast b d k w := by exact_mod_cast (Finset.mem_filter.mp hw).2
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hw' (disorderedGWForestWeight_nonneg b d k p hp hp1 w)

theorem disorderedGWForestTotal_tail (b d k L : ℕ) (p z v : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (hz : 1≤z) (hzv : z≤v) (hGate : z*((1-p)+p*v^b)≤v) :
    (∑ w∈Finset.univ.filter (fun w : DisorderedGWForest b d k=>L≤disorderedGWForestTotal b d k w),
      disorderedGWForestWeight b d k p w) ≤ v^k/z^L := by
  have hz' : 0<z := zero_lt_one.trans_le hz
  apply (le_div_iff₀ (pow_pos hz' _)).mpr
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun w hw=>mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (Finset.mem_filter.mp hw).2) (disorderedGWForestWeight_nonneg b d k p hp hp1 w))).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _=>mul_nonneg
    (disorderedGWForestWeight_nonneg b d k p hp hp1 w) (pow_nonneg hz'.le _))).trans ?_
  rw [disorderedGWForestTotal_moment]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun w _=>mul_nonneg
    (disorderedGWWeight_nonneg b p hp hp1 d w) (pow_nonneg hz'.le _)))
    (disorderedGWTotalPGF_le b p z v hp hp1 hz'.le hzv hGate d) _
end TFIMCKG
