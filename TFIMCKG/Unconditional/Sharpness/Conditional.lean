module

public import TFIMCKG.FiniteFKAssociation

/-!
Finite conditioning for the monotone decision-tree inequality.
A transcript fixes the coordinates in a finite set. Full support ensures that
all conditional laws used here, even off the actual exploration path, exist.
-/
@[expose] public noncomputable section

namespace TFIMCKG.Sharpness
open scoped Classical
variable {E : Type} [Fintype E] [DecidableEq E]

/-- A positive density on the Boolean lattice satisfying the FKG lattice condition. -/
structure Law (E : Type) where
  w : (E → Bool) → ℝ
  pos : ∀ a, 0 < w a
  lattice : ∀ a b, w a * w b ≤ w (a ⊓ b) * w (a ⊔ b)

namespace Law
variable (μ : Law E) (S : Finset E) (f g : (E → Bool) → ℝ) (x : E → Bool)

def restrict (y : E → Bool) : ℝ :=
  if Set.EqOn x y (↑S : Set E) then μ.w y else 0

def total : ℝ := ∑ y, μ.w y

def avg : ℝ := (∑ y, μ.w y * f y) / μ.total

def mass : ℝ := ∑ y, μ.restrict S x y

def cond : ℝ := (∑ y, μ.restrict S x y * f y) / μ.mass S x

def cov : ℝ := μ.avg (fun y => f y * g y) - μ.avg f * μ.avg g

theorem total_pos : 0 < μ.total :=
  Finset.sum_pos (fun i _ => μ.pos i) Finset.univ_nonempty

omit [Fintype E] [DecidableEq E] in
theorem restrict_nonneg (y : E → Bool) : 0 ≤ μ.restrict S x y :=
  ite_nonneg (μ.pos y).le le_rfl

theorem mass_pos : 0 < μ.mass S x := by
  apply Finset.sum_pos' (fun y _ => μ.restrict_nonneg S x y)
  exact ⟨x, Finset.mem_univ x, by rw [restrict, ite_eq_left (Set.eqOn_refl _ _)]; exact μ.pos x⟩

theorem avg_mono {f g : (E → Bool) → ℝ} (h : ∀ y, f y ≤ g y) :
    μ.avg f ≤ μ.avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h y) (μ.pos y).le) μ.total_pos.le

theorem cond_mono_fun {f g : (E → Bool) → ℝ} (h : ∀ y, f y ≤ g y) :
    μ.cond S f x ≤ μ.cond S g x :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h y) (μ.restrict_nonneg S x y)) (μ.mass_pos S x).le

theorem avg_const (c : ℝ) : μ.avg (fun _ => c) = c := by
  unfold avg
  rw [← Finset.sum_mul, mul_comm]
  exact mul_div_cancel_right₀ c μ.total_pos.ne'

theorem avg_add : μ.avg (fun y => f y + g y) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib, add_div]

theorem avg_sub : μ.avg (fun y => f y - g y) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib, sub_div]

theorem avg_mul (c : ℝ) : μ.avg (fun y => c * f y) = c * μ.avg f := by
  unfold avg
  simp_rw [mul_left_comm (μ.w _) c]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem avg_sum {α : Type} (s : Finset α) (F : α → (E → Bool) → ℝ) :
    μ.avg (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, μ.avg (F i) := by
  simp only [avg, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem cond_congr {x y : E → Bool} (h : Set.EqOn x y (↑S : Set E)) :
    μ.cond S f x = μ.cond S f y := by
  have ht : μ.restrict S x = μ.restrict S y := by
    funext z
    have hiff : Set.EqOn x z (↑S : Set E) ↔ Set.EqOn y z (↑S : Set E) :=
      ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩
    simp only [restrict, hiff]
  simp only [cond, mass, ht]

theorem cond_const_on (c : ℝ) (h : ∀ y, Set.EqOn x y (↑S : Set E) → f y = c) :
    μ.cond S f x = c := by
  apply (div_eq_iff (μ.mass_pos S x).ne').mpr
  rw [mul_comm, mass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases he : Set.EqOn x y (↑S : Set E)
  · rw [h y he]
  · simp [restrict, he]

theorem cond_empty : μ.cond ∅ f x = μ.avg f := by
  simp [cond, restrict, mass, avg, total]

theorem cond_nonneg (hf : 0 ≤ f) : 0 ≤ μ.cond S f x :=
  div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (μ.restrict_nonneg S x y) (hf y))
    (μ.mass_pos S x).le

theorem cond_mono (hf : 0 ≤ f) (hm : Monotone f) : Monotone (μ.cond S f) := by
  intro a b hab
  have aux (u v : E → Bool) :
      μ.restrict S a u * μ.restrict S b v ≤
      μ.restrict S a (u ⊓ v) * μ.restrict S b (u ⊔ v) := by
    by_cases ha : Set.EqOn a u (↑S : Set E)
    · by_cases hb : Set.EqOn b v (↑S : Set E)
      · have h₁ : Set.EqOn a (u ⊓ v) (↑S : Set E) := by
          intro i hi
          rw [Pi.inf_apply, ← ha hi, ← hb hi, inf_eq_left.mpr (hab i)]
        have h₂ : Set.EqOn b (u ⊔ v) (↑S : Set E) := by
          intro i hi
          rw [Pi.sup_apply, ← ha hi, ← hb hi, sup_eq_right.mpr (hab i)]
        simpa only [restrict, ha, hb, h₁, h₂, ite_true] using μ.lattice u v
      · rw [show μ.restrict S b v = 0 from ite_eq_right hb, mul_zero]
        exact mul_nonneg (μ.restrict_nonneg ..) (μ.restrict_nonneg ..)
    · rw [show μ.restrict S a u = 0 from ite_eq_right ha, zero_mul]
      exact mul_nonneg (μ.restrict_nonneg ..) (μ.restrict_nonneg ..)
  have h := four_functions_theorem_univ
    (f₁ := fun u => μ.restrict S a u * f u) (f₂ := μ.restrict S b)
    (f₃ := μ.restrict S a) (f₄ := fun v => μ.restrict S b v * f v)
    (fun u => mul_nonneg (μ.restrict_nonneg ..) (hf u)) (μ.restrict_nonneg S b)
    (μ.restrict_nonneg S a) (fun v => mul_nonneg (μ.restrict_nonneg ..) (hf v))
    (fun u v => by
      rw [mul_right_comm, ← mul_assoc]
      exact mul_le_mul (aux u v) (hm le_sup_left) (hf u)
        (mul_nonneg (μ.restrict_nonneg ..) (μ.restrict_nonneg ..)))
  apply (div_le_div_iff₀ (μ.mass_pos S a) (μ.mass_pos S b)).mpr
  rw [mul_comm _ (μ.mass S a)]
  exact h

theorem assoc (hf : 0 ≤ f) (hg : 0 ≤ g) (hm : Monotone f) (hn : Monotone g) :
    μ.avg f * μ.avg g ≤ μ.avg (fun y => f y * g y) := by
  have h := fkg f g μ.w (fun i => (μ.pos i).le) hf hg hm hn μ.lattice
  unfold avg
  rw [← mul_div_mul_comm, div_le_div_iff₀ (mul_pos μ.total_pos μ.total_pos) μ.total_pos]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ μ.total_pos.le
  rw [mul_comm _ μ.total]
  exact h

theorem cov_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) (hm : Monotone f) (hn : Monotone g) :
    0 ≤ μ.cov f g := sub_nonneg.mpr (μ.assoc f g hf hg hm hn)

theorem avg_cond : μ.avg (μ.cond S f) = μ.avg f := by
  apply congrArg (fun r => r / μ.total)
  have he (u v : E → Bool) : μ.w u * (μ.restrict S u v * f v) / μ.mass S u =
      μ.w v * f v * μ.restrict S v u / μ.mass S v := by
    by_cases h : Set.EqOn u v (↑S : Set E)
    · have hm : μ.mass S u = μ.mass S v := by
        apply Finset.sum_congr rfl
        intro y _
        have iff' : Set.EqOn u y (↑S : Set E) ↔ Set.EqOn v y (↑S : Set E) :=
          ⟨fun z => h.symm.trans z, fun z => h.trans z⟩
        simp [restrict, iff']
      rw [hm, restrict, restrict, ite_eq_left h, ite_eq_left h.symm]
      ring
    · have hn : ¬ Set.EqOn v u (↑S : Set E) := fun z => h z.symm
      simp [restrict, h, hn]
  have haux (u : E → Bool) :
      μ.w u * μ.cond S f u = ∑ v, μ.w v * f v * μ.restrict S v u / μ.mass S v := by
    simp_rw [← he, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp only [cond, div_eq_mul_inv, mul_assoc]
  simp_rw [haux]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← div_eq_mul_inv]
  exact mul_div_cancel_right₀ _ (μ.mass_pos S v).ne'

/-- In a finite cube the covariance of the conditional means is nonnegative. -/
theorem avg_cond_mul (hf : 0 ≤ f) (hg : 0 ≤ g) (hm : Monotone f) (hn : Monotone g) :
    μ.avg f * μ.avg g ≤ μ.avg (fun y => μ.cond S f y * μ.cond S g y) := by
  have h := μ.assoc (μ.cond S f) (μ.cond S g)
    (fun y => μ.cond_nonneg S f y hf) (fun y => μ.cond_nonneg S g y hg)
    (μ.cond_mono S f hf hm) (μ.cond_mono S g hg hn)
  rwa [avg_cond, avg_cond] at h

def bit (e : E) (a : E → Bool) : ℝ := if a e then 1 else 0

omit [Fintype E] [DecidableEq E] in
theorem bit_nonneg (e : E) : 0 ≤ bit e :=
  fun _ => ite_nonneg zero_le_one le_rfl

omit [Fintype E] [DecidableEq E] in
theorem bit_le_one (e : E) (a : E → Bool) : bit e a ≤ 1 :=
  by unfold bit; split <;> norm_num

omit [Fintype E] [DecidableEq E] in
theorem bit_mono (e : E) : Monotone (bit e) := by
  intro a b hab
  have h := hab e
  unfold bit
  cases ha : a e <;> cases hb : b e <;> simp_all
  exact ((by decide : ¬ (true ≤ false)) h).elim

theorem cond_bit_mem (e : E) : μ.cond S (bit e) x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨μ.cond_nonneg S _ x (bit_nonneg e), ?_⟩
  exact (μ.cond_mono_fun S x (bit_le_one e)).trans_eq
    (μ.cond_const_on S (fun _ => 1) x 1 fun _ _ => rfl)

variable {S : Finset E} {e : E}

private theorem split_sum (he : e ∉ S) :
    (∑ y, μ.restrict S x y * f y) =
      (∑ y, μ.restrict (insert e S) (Function.update x e false) y * f y) +
      (∑ y, μ.restrict (insert e S) (Function.update x e true) y * f y) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have h (b : Bool) : Set.EqOn (Function.update x e b) y (↑(insert e S) : Set E) ↔
      Set.EqOn x y (↑S : Set E) ∧ b = y e := by
    constructor
    · intro hh
      refine ⟨?_, by simpa using hh (show e ∈ (↑(insert e S) : Set E) by simp)⟩
      intro i hi
      have hne : i ≠ e := by rintro rfl; exact he hi
      simpa only [Function.update_of_ne hne] using
        hh (show i ∈ (↑(insert e S) : Set E) from Finset.mem_insert_of_mem hi)
    · rintro ⟨h₁,h₂⟩ i hi
      by_cases hn : i=e
      · subst i; simpa only [Function.update_self] using h₂
      rw [Function.update_of_ne hn, h₁ ((Finset.mem_insert.mp hi).resolve_left hn)]
  simp only [restrict, h]
  cases hy : y e <;> simp

theorem cond_split (he : e ∉ S) :
    μ.cond S f x =
      (1 - μ.cond S (bit e) x) * μ.cond (insert e S) f (Function.update x e false) +
      μ.cond S (bit e) x * μ.cond (insert e S) f (Function.update x e true) := by
  have ht (b : Bool) (c : ℝ) (hc : c = if b then 1 else 0) :
      (∑ y, μ.restrict (insert e S) (Function.update x e b) y * bit e y) =
        c * μ.mass (insert e S) (Function.update x e b) := by
    apply (div_eq_iff (μ.mass_pos _ _).ne').mp
    apply μ.cond_const_on
    intro y hy
    have hu := hy (show e ∈ (↑(insert e S) : Set E) by simp)
    rw [Function.update_self] at hu
    rw [bit, ← hu, hc]
  have hp : μ.cond S (bit e) x =
      μ.mass (insert e S) (Function.update x e true) / μ.mass S x := by
    rw [cond, μ.split_sum (bit e) x he, ht false 0 rfl, ht true 1 rfl, zero_mul,zero_add,one_mul]
  have hs := μ.split_sum (fun _ => 1) x he
  simp only [mul_one] at hs
  change μ.mass S x = μ.mass (insert e S) (Function.update x e false) +
    μ.mass (insert e S) (Function.update x e true) at hs
  have hq : 1 - μ.cond S (bit e) x =
      μ.mass (insert e S) (Function.update x e false) / μ.mass S x := by
    rw [hp, sub_eq_iff_eq_add, ← add_div, eq_div_iff (μ.mass_pos S x).ne', one_mul, hs]
  rw [hq,hp,cond,μ.split_sum f x he,cond,cond,add_div]
  have h₁ := μ.mass_pos (insert e S) (Function.update x e false)
  have h₂ := μ.mass_pos (insert e S) (Function.update x e true)
  congr 1 <;> field_simp

theorem cond_insert_const (b : Bool) :
    μ.cond (insert e S) (fun y => f y * bit e y) (Function.update x e b) =
    μ.cond (insert e S) f (Function.update x e b) * (if b then 1 else 0) := by
  let z := Function.update x e b
  unfold cond
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  apply congrArg (· / _)
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : Set.EqOn z y (↑(insert e S) : Set E)
  · have hb := hy (show e ∈ (↑(insert e S) : Set E) by simp)
    simp only [z, Function.update_self] at hb
    simp only [bit, ← hb, mul_assoc]
  · simp only [restrict, show ¬ Set.EqOn (Function.update x e b) y (↑(insert e S) : Set E) from hy,
      ite_false, zero_mul]

theorem cond_cov_eq (he : e ∉ S) :
    μ.cond S (fun y => f y * bit e y) x - μ.cond S f x * μ.cond S (bit e) x =
      μ.cond S (bit e) x * (1 - μ.cond S (bit e) x) *
        (μ.cond (insert e S) f (Function.update x e true) -
          μ.cond (insert e S) f (Function.update x e false)) := by
  rw [μ.cond_split _ x he, μ.cond_insert_const f x _,
    μ.cond_insert_const f x _, μ.cond_split f x he]
  norm_num
  ring

end Law
end TFIMCKG.Sharpness
