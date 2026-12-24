module
public import TFIMCKG.DisorderedResamplingGenerations
/-! A depth n forest has the exact generation-j law for j≤n,
not merely an estimate for its final generation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def disorderedGWGenerationPGF (b d j : ℕ) (p z : ℝ) : ℝ :=
  ∑ w : DisorderedGWTree b d,disorderedGWWeight b p d w*z^(disorderedGWGeneration b d j w)

theorem disorderedGWGenerationPGF_zero (b d : ℕ) (p z : ℝ) :
    disorderedGWGenerationPGF b d 0 p z=z := by
  simp only [disorderedGWGenerationPGF,disorderedGWGeneration,pow_one,
    ←Finset.sum_mul,disorderedGWWeight_sum,one_mul]

theorem disorderedGWGenerationPGF_succ (b d j : ℕ) (p z : ℝ) :
    disorderedGWGenerationPGF b (d+1) (j+1) p z =
      (1-p)+p*(disorderedGWGenerationPGF b d j p z)^b := by
  let T := DisorderedGWTree b d
  let F (w : T) := disorderedGWWeight b p d w*z^(disorderedGWGeneration b d j w)
  change (∑ w : Unit⊕(Fin b→T),disorderedGWWeight b p (d+1) w*z^(disorderedGWGeneration b (d+1) (j+1) w))=_
  rw [Fintype.sum_sum_type]
  have he : (∑ w : Fin b→T,disorderedGWWeight b p (d+1) (.inr w)*
      z^(disorderedGWGeneration b (d+1) (j+1) (.inr w))) =
      p*(∑ w : Fin b→T,∏ i,F (w i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change (p*∏ i,disorderedGWWeight b p d (w i))*z^(∑ i,disorderedGWGeneration b d j (w i))=_
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    ring
  have hπ : (∑ w : Fin b→T,∏ i,F (w i))=(∑ w : T,F w)^b :=
    (disordered_finiteProduct_sum (fun (_:Fin b)=>F)).trans (by simp)
  have hUnit : (∑ a : Unit,disorderedGWWeight b p (d+1) (.inl a)*
      z^(disorderedGWGeneration b (d+1) (j+1) (.inl a)))=1-p := by
    change (∑ _a : Unit,(1-p)*z^0)=1-p
    simp
  rw [he,hπ,hUnit]
  rfl

theorem disorderedGWGenerationPGF_eq_last (b d j : ℕ) (hj : j≤d) (p z : ℝ) :
    disorderedGWGenerationPGF b d j p z=disorderedGWLastPGF b p z j := by
  induction j generalizing d with
  | zero => rw [disorderedGWGenerationPGF_zero,disorderedGWLastPGF_zero]
  | succ j ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [disorderedGWGenerationPGF_succ,disorderedGWLastPGF_succ,
        ih d (Nat.le_of_succ_le_succ hj)]

theorem disorderedGWForestGeneration_PGF (b d k j : ℕ) (hj : j≤d) (p z : ℝ) :
    (∑ w,disorderedGWForestWeight b d k p w*z^(disorderedGWForestGeneration b d k j w)) =
      (disorderedGWLastPGF b p z j)^k := by
  unfold disorderedGWForestWeight disorderedGWForestGeneration
  simp_rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  exact (disordered_finiteProduct_sum (fun (_:Fin k) w=>
    disorderedGWWeight b p d w*z^(disorderedGWGeneration b d j w))).trans
    (by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]; change (disorderedGWGenerationPGF b d j p z)^k = _; rw [disorderedGWGenerationPGF_eq_last b d j hj])

theorem disorderedGWForestGeneration_mean (b d k j : ℕ) (hj : j≤d) (p : ℝ) :
    (∑ w,disorderedGWForestWeight b d k p w*(disorderedGWForestGeneration b d k j w:ℝ)) =
      (k:ℝ)*(p*(b:ℝ))^j := by
  have h (w : DisorderedGWForest b d k) :
      HasDerivAt (fun z : ℝ=>disorderedGWForestWeight b d k p w*z^(disorderedGWForestGeneration b d k j w))
        (disorderedGWForestWeight b d k p w*(disorderedGWForestGeneration b d k j w:ℝ)) 1 := by
    simpa using ((hasDerivAt_pow (disorderedGWForestGeneration b d k j w) (1:ℝ)).const_mul
      (disorderedGWForestWeight b d k p w))
  have h₁ : HasDerivAt (fun z : ℝ=>∑ w,disorderedGWForestWeight b d k p w*z^(disorderedGWForestGeneration b d k j w))
      (∑ w,disorderedGWForestWeight b d k p w*(disorderedGWForestGeneration b d k j w:ℝ)) 1 :=
    HasDerivAt.fun_sum (fun w _=>h w)
  have h₂ : HasDerivAt (fun z : ℝ=>(disorderedGWLastPGF b p z j)^k) ((k:ℝ)*(p*(b:ℝ))^j) 1 := by
    simpa [disorderedGWLastPGF_one,Pi.pow_def] using (disorderedGWLastPGF_derivative b p j).pow k
  simp_rw [disorderedGWForestGeneration_PGF b d k j hj] at h₁
  exact h₁.unique h₂

theorem disorderedGWForestGeneration_survival (b d k j : ℕ) (hj : j≤d) (p : ℝ)
    (hp : 0≤p) (hp1 : p≤1) :
    (∑ w∈Finset.univ.filter (fun w : DisorderedGWForest b d k=>0<disorderedGWForestGeneration b d k j w),
      disorderedGWForestWeight b d k p w) ≤ (k:ℝ)*(p*(b:ℝ))^j := by
  rw [←disorderedGWForestGeneration_mean b d k j hj p]
  refine (Finset.sum_le_sum (fun w hw=>?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun w _ _=>mul_nonneg (disorderedGWForestWeight_nonneg b d k p hp hp1 w) (by positivity)))
  have hw' : (1:ℝ)≤disorderedGWForestGeneration b d k j w := by exact_mod_cast (Finset.mem_filter.mp hw).2
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hw' (disorderedGWForestWeight_nonneg b d k p hp hp1 w)

end TFIMCKG
