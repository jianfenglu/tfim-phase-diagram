module
public import TFIMCKG.DisorderedResamplingClipping
public import Mathlib.Algebra.BigOperators.Ring.Finset
/-! Actual finite probabilities for the depth-truncated zero-or-b
Galton–Watson tree, and the exact total-population generating function. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def DisorderedGWTree (b : ℕ) : ℕ→Type
  | 0 => Unit
  | d+1 => Unit ⊕ (Fin b→DisorderedGWTree b d)

noncomputable instance disorderedGWTreeFintype (b : ℕ) : ∀ d, Fintype (DisorderedGWTree b d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 =>
    letI := disorderedGWTreeFintype b d
    inferInstanceAs (Fintype (Unit ⊕ (Fin b→DisorderedGWTree b d)))

def disorderedGWWeight (b : ℕ) (p : ℝ) : (d : ℕ)→DisorderedGWTree b d→ℝ
  | 0, _ => 1
  | d+1, .inl _ => 1-p
  | d+1, .inr t => p*∏ i,disorderedGWWeight b p d (t i)

def disorderedGWTotal (b : ℕ) : (d : ℕ)→DisorderedGWTree b d→ℕ
  | 0, _ => 1
  | d+1, .inl _ => 1
  | d+1, .inr t => 1+∑ i,disorderedGWTotal b d (t i)

def disorderedGWTotalPGF (b : ℕ) (p z : ℝ) (d : ℕ) : ℝ :=
  ∑ w : DisorderedGWTree b d, disorderedGWWeight b p d w * z^(disorderedGWTotal b d w)

theorem disorderedGWWeight_nonneg (b : ℕ) (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (d : ℕ) (w : DisorderedGWTree b d) :
    0≤disorderedGWWeight b p d w := by
  induction d with
  | zero => exact zero_le_one
  | succ d ih =>
    rcases w with (_|w)
    · exact sub_nonneg.mpr hp1
    · exact mul_nonneg hp (Finset.prod_nonneg (fun i _=>ih (w i)))

theorem disorderedGWTotalPGF_zero (b : ℕ) (p z : ℝ) : disorderedGWTotalPGF b p z 0=z := by
  change (∑ w : Unit, (1:ℝ)*z^1)=z
  simp

theorem disorderedGWTotalPGF_succ (b : ℕ) (p z : ℝ) (d : ℕ) :
    disorderedGWTotalPGF b p z (d+1)=z*((1-p)+p*(disorderedGWTotalPGF b p z d)^b) := by
  let T := DisorderedGWTree b d
  let F (x : T) := disorderedGWWeight b p d x*z^(disorderedGWTotal b d x)
  change (∑ w : Unit⊕(Fin b→T),disorderedGWWeight b p (d+1) w*z^(disorderedGWTotal b (d+1) w))=_
  rw [Fintype.sum_sum_type]
  have hPi : (∑ w : Fin b→T, ∏ i,F (w i))=(∑ w : T,F w)^b := by
    have h := Finset.sum_pow' (Finset.univ : Finset T) F b
    simpa only [Fintype.piFinset_univ] using h.symm
  have he : (∑ w : Fin b→T, disorderedGWWeight b p (d+1) (.inr w)*z^(disorderedGWTotal b (d+1) (.inr w))) =
      p*z*(∑ w : Fin b→T,∏ i,F (w i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change (p*∏ i,disorderedGWWeight b p d (w i))*z^(1+∑ i,disorderedGWTotal b d (w i))=_
    rw [pow_add,pow_one,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    ring
  rw [he,hPi]
  have hUnit : (∑ a : Unit, disorderedGWWeight b p (d+1) (.inl a)*z^(disorderedGWTotal b (d+1) (.inl a))) =
      (1-p)*z := by
    change (∑ _a : Unit, (1-p)*z^1)=(1-p)*z
    simp
  rw [hUnit]
  change (1-p)*z+p*z*(disorderedGWTotalPGF b p z d)^b=_
  ring

theorem disorderedGWWeight_sum (b : ℕ) (p : ℝ) (d : ℕ) :
    (∑ w : DisorderedGWTree b d,disorderedGWWeight b p d w)=1 := by
  have h : disorderedGWTotalPGF b p 1 d=1 := by
    induction d with
    | zero => exact disorderedGWTotalPGF_zero b p 1
    | succ d ih => rw [disorderedGWTotalPGF_succ,ih,one_pow]; ring
  simpa only [disorderedGWTotalPGF,one_pow,mul_one] using h

theorem disorderedGWTotalPGF_le (b : ℕ) (p z v : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (hz : 0≤z) (hzv : z≤v) (hGate : z*((1-p)+p*v^b)≤v) (d : ℕ) :
    disorderedGWTotalPGF b p z d≤v := by
  induction d with
  | zero => exact (disorderedGWTotalPGF_zero b p z).trans_le hzv
  | succ d ih =>
    rw [disorderedGWTotalPGF_succ]
    have h₀ : 0≤disorderedGWTotalPGF b p z d := by
      unfold disorderedGWTotalPGF
      exact Finset.sum_nonneg (fun w _=>mul_nonneg (disorderedGWWeight_nonneg b p hp hp1 d w) (pow_nonneg hz _))
    calc
      _ ≤ z*((1-p)+p*v^b) := by
        have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ ih b) hp
        exact mul_le_mul_of_nonneg_left (by linarith only [h]) hz
      _ ≤ _ := hGate

theorem disorderedGWTotal_tail (b d L : ℕ) (p z v : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (hz : 1≤z) (hzv : z≤v) (hGate : z*((1-p)+p*v^b)≤v) :
    (∑ w ∈ (Finset.univ.filter (fun w : DisorderedGWTree b d=>L≤disorderedGWTotal b d w)),
      disorderedGWWeight b p d w) ≤ v/z^L := by
  have hz' : 0<z := zero_lt_one.trans_le hz
  apply (le_div_iff₀ (pow_pos hz' _)).mpr
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun w hw=>mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (Finset.mem_filter.mp hw).2) (disorderedGWWeight_nonneg b p hp hp1 d w))).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _=>mul_nonneg
    (disorderedGWWeight_nonneg b p hp hp1 d w) (pow_nonneg hz'.le _))).trans ?_
  exact disorderedGWTotalPGF_le b p z v hp hp1 hz'.le hzv hGate d

end TFIMCKG
