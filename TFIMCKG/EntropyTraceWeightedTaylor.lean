module
public import TFIMCKG.EntropyTraceOverlap
public import TFIMCKG.EntropyTraceTaylorScalar

/-! Sum scalar Taylor defects with the exact nonnegative overlap weights.
A finite-dimensional constant is sufficient: this differentiability step
is not the dimension-free CDL derivative bound. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix BigOperators Matrix.Norms.L2Operator

theorem entropyTrace_weighted_abs_bound {ι : Type*} [Fintype ι]
    (w d : ι→ℝ) (r : ℝ) (hr : 0≤r) (hw : ∀i,0≤w i)
    (hSq : ∑i,(d i)^2*w i=r^2) :
    ∑i,|d i| *w i≤(1+∑i,w i)*r/2 := by
  by_cases hz : r=0
  · rw [hz,zero_pow (by decide : (2:ℕ)≠0)] at hSq
    have he (i : ι) : |d i| *w i=0 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _=>mul_nonneg (sq_nonneg (d j)) (hw j))).mp hSq i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with h|h
      · have hz : d i=0 := by nlinarith only [h]
        simp [hz]
      · simp [h]
    simp only [he,Finset.sum_const_zero,hz,mul_zero,zero_div,le_refl]
  · have hp : 0<r := lt_of_le_of_ne hr (Ne.symm hz)
    have hYoung (i : ι) : (2*r)*(|d i| *w i) ≤ (d i)^2*w i+r^2*w i := by
      have hh : 2*r*|d i|≤(d i)^2+r^2 := by
        rw [←sq_abs (d i)]
        nlinarith only [sq_nonneg (|d i|-r)]
      have h := mul_le_mul_of_nonneg_right hh (hw i)
      simpa only [add_mul,mul_assoc] using h
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hYoung i)
    rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,hSq] at hh
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (mul_le_mul_iff_of_pos_left hp).mp
    calc
      _ = (2*r)*(∑i,|d i| *w i) := by ring
      _ ≤ r^2+r^2*∑i,w i := hh
      _ = _ := by ring

theorem entropyTrace_overlap_taylor_bound {n : Type*} [Fintype n] [DecidableEq n]
    (f f' : ℝ→ℝ) (hD : ∀ x,HasDerivAt f (f' x) x) (hC : Continuous f')
    (a b ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      (∀ i,hA.eigenvalues i∈Icc a b) → (∀ j,hB.eigenvalues j∈Icc a b) →
      let r := ‖gaussianVectorizeEquiv n (A-B)‖
      |(cfc f A).trace.re-(cfc f B).trace.re-((A-B)*cfc f' B).trace.re| ≤
        ε*((1+(Fintype.card n:ℝ))/2)*r+C*r^2 := by
  obtain ⟨C,hC0,hT⟩ := entropyTrace_scalar_taylor_bound f f' hD hC a b ε hε
  refine ⟨C,hC0,?_⟩
  intro A B hA hB hAI hBI r
  let d (p : n×n) := hA.eigenvalues p.1-hB.eigenvalues p.2
  let w (p : n×n) := eigenbasisOverlap hA hB p.1 p.2
  let v (p : n×n) := f (hA.eigenvalues p.1)-f (hB.eigenvalues p.2)-f' (hB.eigenvalues p.2)*d p
  have hw (p : n×n) : 0≤w p := sq_nonneg _
  have hSq : ∑p,(d p)^2*w p=r^2 := by
    rw [Fintype.sum_prod_type]
    exact entropyTraceOverlap_sqDistance hA hB
  have hMass : ∑p,w p=(Fintype.card n:ℝ) := by
    rw [Fintype.sum_prod_type]
    exact entropyTraceOverlap_mass hA hB
  have hh := entropyTrace_weighted_abs_bound w d r (norm_nonneg _) hw hSq
  rw [hMass] at hh
  rw [entropyTraceOverlap_remainder hA hB f f']
  have hEq : ∑i,∑j,(f (hA.eigenvalues i)-f (hB.eigenvalues j)-
      f' (hB.eigenvalues j)*(hA.eigenvalues i-hB.eigenvalues j))*eigenbasisOverlap hA hB i j =
      ∑p,v p*w p := (Fintype.sum_prod_type (fun p : n×n=>v p*w p)).symm
  rw [hEq]
  calc
    _ ≤ ∑p,|v p*w p| := by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun p=>v p*w p)
    _ ≤ ∑p,(ε*|d p|+C*(d p)^2)*w p := by
      apply Finset.sum_le_sum
      intro p _
      rw [abs_mul,abs_of_nonneg (hw p)]
      exact mul_le_mul_of_nonneg_right (hT _ (hAI p.1) _ (hBI p.2)) (hw p)
    _ = ε*(∑p,|d p| *w p)+C*r^2 := by
      simp only [add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum,hSq]
    _ ≤ _ := by
      have h' : (∑p,|d p| *w p)≤((1+(Fintype.card n:ℝ))/2)*r := hh.trans_eq (by ring)
      rw [mul_assoc ε]
      exact add_le_add (mul_le_mul_of_nonneg_left h' hε.le) le_rfl

end TFIMCKG
