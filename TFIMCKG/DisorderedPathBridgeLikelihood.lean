module
public import TFIMCKG.DisorderedWorldlineKernel
public import Mathlib.Analysis.SpecialFunctions.Exp
/-! Uniform likelihood-ratio and reconstruction costs of a finite
zero-field path bridge tilted by a bounded longitudinal integral.
These estimates are independent of the length of the fine mesh. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {Ω : Type*} [Fintype Ω]

def disorderedBridgeNormalizer (q h : Ω→ℝ) : ℝ := ∑ x,q x*Real.exp (h x)

def disorderedBridgeTilt (q h : Ω→ℝ) (x : Ω) : ℝ :=
  q x*Real.exp (h x)/disorderedBridgeNormalizer q h

theorem disorderedBridgeNormalizer_bounds (q h : Ω→ℝ) (a : ℝ)
    (hq : ∀ x,0≤q x) (hq1 : ∑ x,q x=1) (hh : ∀ x, |h x|≤a) :
    Real.exp (-a)≤disorderedBridgeNormalizer q h ∧
      disorderedBridgeNormalizer q h≤Real.exp a := by
  unfold disorderedBridgeNormalizer
  have hb (x : Ω) : Real.exp (-a)≤Real.exp (h x) ∧ Real.exp (h x)≤Real.exp a :=
    ⟨Real.exp_le_exp.mpr ((abs_le.mp (hh x)).1),Real.exp_le_exp.mpr ((abs_le.mp (hh x)).2)⟩
  constructor
  · calc
      _ = ∑ x,q x*Real.exp (-a) := by rw [←Finset.sum_mul,hq1,one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hb x).1 (hq x))
  · calc
      _ ≤ ∑ x,q x*Real.exp a := Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hb x).2 (hq x))
      _ = _ := by rw [←Finset.sum_mul,hq1,one_mul]

theorem disorderedBridgeTilt_bounds (q h : Ω→ℝ) (a : ℝ)
    (hq : ∀ x,0≤q x) (hq1 : ∑ x,q x=1) (hh : ∀ x, |h x|≤a) (x : Ω) :
    Real.exp (-2*a)*q x ≤ disorderedBridgeTilt q h x ∧
      disorderedBridgeTilt q h x≤Real.exp (2*a)*q x := by
  obtain ⟨hL,hU⟩ := disorderedBridgeNormalizer_bounds q h a hq hq1 hh
  have hP : 0<disorderedBridgeNormalizer q h := (Real.exp_pos _).trans_le hL
  have h₁ : Real.exp (-a)≤Real.exp (h x) := Real.exp_le_exp.mpr ((abs_le.mp (hh x)).1)
  have h₂ : Real.exp (h x)≤Real.exp a := Real.exp_le_exp.mpr ((abs_le.mp (hh x)).2)
  unfold disorderedBridgeTilt
  constructor
  · apply (le_div_iff₀ hP).mpr
    calc
      _ ≤ (Real.exp (-2*a)*q x)*Real.exp a :=
        mul_le_mul_of_nonneg_left hU (mul_nonneg (Real.exp_pos _).le (hq x))
      _ = q x * Real.exp (-a) := by
        rw [mul_comm (Real.exp (-2*a)),mul_assoc,←Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (hq x)
  · apply (div_le_iff₀ hP).mpr
    calc
      _ ≤ q x*Real.exp a := mul_le_mul_of_nonneg_left h₂ (hq x)
      _ = (Real.exp (2*a)*q x)*Real.exp (-a) := by
        rw [mul_comm (Real.exp (2*a)),mul_assoc,←Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (mul_nonneg (Real.exp_pos _).le (hq x))

theorem disorderedBridgeTilt_sum (q h : Ω→ℝ) (a : ℝ)
    (hq : ∀ x,0≤q x) (hq1 : ∑ x,q x=1) (hh : ∀ x,|h x|≤a) :
    ∑ x,disorderedBridgeTilt q h x=1 := by
  unfold disorderedBridgeTilt
  rw [←Finset.sum_div]
  exact div_self ((Real.exp_pos _).trans_le (disorderedBridgeNormalizer_bounds q h a hq hq1 hh).1).ne'

theorem disorderedBridgeTilt_abs_sub_sum (q h : Ω→ℝ) (a : ℝ) (ha : 0≤a)
    (hq : ∀ x,0≤q x) (hq1 : ∑ x,q x=1) (hh : ∀ x,|h x|≤a) :
    ∑ x, |disorderedBridgeTilt q h x-q x| ≤ Real.exp (2*a)-1 := by
  have hb : 1-Real.exp (-2*a)≤Real.exp (2*a)-1 := by
    have H := add_le_add (Real.add_one_le_exp (2*a)) (Real.add_one_le_exp (-2*a))
    linarith
  have hloc (x : Ω) : |disorderedBridgeTilt q h x-q x| ≤ (Real.exp (2*a)-1)*q x := by
    obtain ⟨h₁,h₂⟩ := disorderedBridgeTilt_bounds q h a hq hq1 hh x
    apply abs_le.mpr
    constructor
    · have HL := mul_le_mul_of_nonneg_right hb (hq x)
      linarith only [HL,h₁]
    · linarith only [h₂]
  calc
    _ ≤ ∑ x,(Real.exp (2*a)-1)*q x := Finset.sum_le_sum (fun x _=>hloc x)
    _ = _ := by rw [←Finset.mul_sum,hq1,mul_one]

/-- For equal bridge endpoints the no-flip atom can give the sharper
quadratic error. Both the original and tilted laws concentrate there. -/
theorem disorderedBridgeTilt_abs_sub_sum_atom (q h : Ω→ℝ) (a : ℝ)
    (hq : ∀ x,0≤q x) (hq1 : ∑ x,q x=1) (hh : ∀ x,|h x|≤a) (o : Ω) :
    ∑ x,|disorderedBridgeTilt q h x-q x| ≤
      2*(1+Real.exp (2*a))*(∑ x ∈ (Finset.univ.erase o),q x) := by
  let p := disorderedBridgeTilt q h
  let A := Finset.univ.erase o
  have hP (x : Ω) : 0≤p x := by
    exact (mul_nonneg (Real.exp_pos _).le (hq x)).trans
      (disorderedBridgeTilt_bounds q h a hq hq1 hh x).1
  have hps : ∑ x,p x=1 := disorderedBridgeTilt_sum q h a hq hq1 hh
  have hsplit (f : Ω→ℝ) : ∑ x∈A,f x + f o=∑ x,f x :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have he : p o-q o = - (∑ x∈A,(p x-q x)) := by
    rw [Finset.sum_sub_distrib]
    linarith only [hsplit p,hsplit q,hps,hq1]
  change (∑ x,|p x-q x|) ≤ _
  rw [←hsplit (fun x=>|p x-q x|),he,abs_neg]
  have hTri := Finset.abs_sum_le_sum_abs (f:=fun x=>p x-q x) A
  have hb : ∑ x∈A,|p x-q x| ≤ (1+Real.exp (2*a))*(∑ x∈A,q x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have H := (disorderedBridgeTilt_bounds q h a hq hq1 hh x).2
    change p x ≤ _ at H
    have H' : |p x-q x|≤p x+q x := by
      apply abs_le.mpr
      constructor <;> linarith only [hq x,hP x]
    exact H'.trans (by linarith only [H])
  linarith only [hTri,hb]


theorem disorderedBridgeTilt_abs_sub_sum_atom_complement (q h : Ω→ℝ) (a : ℝ)
    (hq : ∀ x,0≤q x) (hq1 : ∑ x,q x=1) (hh : ∀ x,|h x|≤a) (o : Ω) :
    ∑ x,|disorderedBridgeTilt q h x-q x| ≤ 2*(1+Real.exp (2*a))*(1-q o) := by
  have h := disorderedBridgeTilt_abs_sub_sum_atom q h a hq hq1 hh o
  simpa only [Finset.sum_erase_eq_sub (Finset.mem_univ _),hq1] using h

end TFIMCKG
