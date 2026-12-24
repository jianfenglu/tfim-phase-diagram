module
public import TFIMCKG.DisorderedResamplingTree
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
/-! The expected last generation of the finite branching process is
exactly (bp)^d, obtained from its generating function. This gives
the small-generation stopping contribution's survival bound. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def disorderedGWLast (b : ℕ) : (d : ℕ)→DisorderedGWTree b d→ℕ
  | 0, _ => 1
  | d+1, .inl _ => 0
  | d+1, .inr t => ∑ i,disorderedGWLast b d (t i)

def disorderedGWLastPGF (b : ℕ) (p z : ℝ) (d : ℕ) : ℝ :=
  ∑ w : DisorderedGWTree b d, disorderedGWWeight b p d w * z^(disorderedGWLast b d w)

theorem disorderedGWLastPGF_zero (b : ℕ) (p z : ℝ) : disorderedGWLastPGF b p z 0=z := by
  change (∑ w : Unit, (1:ℝ)*z^1)=z
  simp

theorem disorderedGWLastPGF_one (b : ℕ) (p : ℝ) (d : ℕ) : disorderedGWLastPGF b p 1 d=1 := by
  simp only [disorderedGWLastPGF,one_pow,mul_one,disorderedGWWeight_sum]

theorem disorderedGWLastPGF_succ (b : ℕ) (p z : ℝ) (d : ℕ) :
    disorderedGWLastPGF b p z (d+1)=(1-p)+p*(disorderedGWLastPGF b p z d)^b := by
  let T := DisorderedGWTree b d
  let F (x : T) := disorderedGWWeight b p d x*z^(disorderedGWLast b d x)
  change (∑ w : Unit⊕(Fin b→T),disorderedGWWeight b p (d+1) w*z^(disorderedGWLast b (d+1) w))=_
  rw [Fintype.sum_sum_type]
  have hPi : (∑ w : Fin b→T, ∏ i,F (w i))=(∑ w : T,F w)^b := by
    have h := Finset.sum_pow' (Finset.univ : Finset T) F b
    simpa only [Fintype.piFinset_univ] using h.symm
  have he : (∑ w : Fin b→T, disorderedGWWeight b p (d+1) (.inr w)*z^(disorderedGWLast b (d+1) (.inr w))) =
      p*(∑ w : Fin b→T,∏ i,F (w i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change (p*∏ i,disorderedGWWeight b p d (w i))*z^(∑ i,disorderedGWLast b d (w i))=_
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    ring
  rw [he,hPi]
  have hUnit : (∑ a : Unit, disorderedGWWeight b p (d+1) (.inl a)*z^(disorderedGWLast b (d+1) (.inl a))) =
      (1-p) := by
    change (∑ _a : Unit, (1-p)*z^0)=1-p
    simp
  rw [hUnit]
  rfl

theorem disorderedGWLastPGF_derivative (b : ℕ) (p : ℝ) (d : ℕ) :
    HasDerivAt (fun z : ℝ=>disorderedGWLastPGF b p z d) ((p*(b:ℝ))^d) 1 := by
  induction d with
  | zero =>
    simp only [disorderedGWLastPGF_zero,pow_zero]
    exact hasDerivAt_id (1:ℝ)
  | succ d ih =>
    simp_rw [disorderedGWLastPGF_succ]
    have hd := ((ih.pow b).const_mul p).const_add (1-p)
    rw [disorderedGWLastPGF_one,one_pow] at hd
    convert hd using 1 <;> ring

theorem disorderedGWLast_mean (b : ℕ) (p : ℝ) (d : ℕ) :
    (∑ w : DisorderedGWTree b d, disorderedGWWeight b p d w * (disorderedGWLast b d w:ℝ)) =
      (p*(b:ℝ))^d := by
  have hD (w : DisorderedGWTree b d) : HasDerivAt
      (fun z : ℝ=>disorderedGWWeight b p d w*z^(disorderedGWLast b d w))
      (disorderedGWWeight b p d w * (disorderedGWLast b d w:ℝ)) 1 := by
    simpa only [one_pow,mul_one] using
      ((hasDerivAt_pow (disorderedGWLast b d w) (1:ℝ)).const_mul (disorderedGWWeight b p d w))
  have h : HasDerivAt (fun z : ℝ=>disorderedGWLastPGF b p z d)
      (∑ w, disorderedGWWeight b p d w * (disorderedGWLast b d w:ℝ)) 1 :=
    HasDerivAt.fun_sum (fun w _=>hD w)
  exact h.unique (disorderedGWLastPGF_derivative b p d)

theorem disorderedGWLast_survival (b : ℕ) (p : ℝ) (d : ℕ) (hp : 0≤p) (hp1 : p≤1) :
    (∑ w∈Finset.univ.filter (fun w : DisorderedGWTree b d=>0<disorderedGWLast b d w),
      disorderedGWWeight b p d w) ≤ (p*(b:ℝ))^d := by
  rw [←disorderedGWLast_mean b p d]
  refine (Finset.sum_le_sum (fun w hw=>?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun w _ _=>mul_nonneg (disorderedGWWeight_nonneg b p hp hp1 d w) (by positivity)))
  have hw' : (1:ℝ)≤disorderedGWLast b d w := by exact_mod_cast (Finset.mem_filter.mp hw).2
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hw' (disorderedGWWeight_nonneg b p hp hp1 d w)

end TFIMCKG
