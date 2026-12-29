module

public import TFIMCKG.Unconditional.Sharpness.Coupling

/-!
A finite decision-tree transcript. `d y` measures one-sided disagreement
between the actual transcript `x` and a comparison transcript `y`, using
common randomness for the unrevealed bits. Its monotonicity bounds suffice
for the induction, without constructing a space of random tapes.
-/
@[expose] public noncomputable section

namespace TFIMCKG.Sharpness.Law
open scoped Classical
open Function
variable {E : Type} [Fintype E] [DecidableEq E]
variable {μ : Law E} {S : Finset E} {f : (E → Bool) → ℝ} {x : E → Bool}

structure Transcript (μ : Law E) (S : Finset E) (f : (E → Bool) → ℝ) (x : E → Bool) where
  d : (E → Bool) → ℝ
  diag : d x = 0
  localize : ∀ {y z}, Set.EqOn y z (↑S : Set E) → d y = d z
  anti : Antitone d
  mono : Monotone (fun y => d y + μ.cond S f y)

namespace Transcript

def leaf (μ : Law E) (hf : 0 ≤ f) (hm : Monotone f) (hbool : ∀ y, f y = 0 ∨ f y = 1)
    (hdet : ∀ y, Set.EqOn x y (↑S : Set E) → f y = f x) :
    Transcript μ S f x where
  d y := f x * (1 - μ.cond S f y)
  diag := by
    rw [μ.cond_const_on S f x _ hdet]
    rcases hbool x with h|h <;> simp [h]
  localize := fun {y z} h => by rw [μ.cond_congr S f h]
  anti := fun _ _ h => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (μ.cond_mono S f hf hm h) _) (hf x)
  mono := by
    intro y z h
    dsimp only
    rcases hbool x with ha|ha
    · rw [ha,zero_mul,zero_mul,zero_add,zero_add]
      exact μ.cond_mono S f hf hm h
    · simp only [ha, one_mul, sub_add_cancel, le_refl]

omit [Fintype E] in
private theorem update_le {y z : E → Bool} (h : y ≤ z) (e : E)
    {a b : Bool} (hab : a ≤ b) : update y e a ≤ update z e b := by
  intro i
  by_cases hi : i = e
  · subst i; simpa only [update_self] using hab
  · simpa only [update_of_ne hi] using h i

omit [Fintype E] in
private theorem update_eqOn {y z : E → Bool} (h : Set.EqOn y z (↑S : Set E))
    (e : E) (a : Bool) :
    Set.EqOn (update y e a) (update z e a) (↑(insert e S) : Set E) := by
  intro i hi
  by_cases hn : i=e
  · subst i; simp
  simp only [update_of_ne hn, h ((Finset.mem_insert.mp hi).resolve_left hn)]

variable {e : E}
variable (D₀ : Transcript μ (insert e S) f (update x e false))
  (D₁ : Transcript μ (insert e S) f (update x e true))

def step (he : e ∉ S)
    (D₀ : Transcript μ (insert e S) f (update x e false))
    (D₁ : Transcript μ (insert e S) f (update x e true)) :
    Transcript μ S f x where
  d y := coupled (μ.cond S (bit e) x) (μ.cond S (bit e) y)
    (D₀.d (update y e false)) (D₀.d (update y e true))
    (D₁.d (update y e false)) (D₁.d (update y e true))
  diag := by rw [D₀.diag, D₁.diag, coupled_diag]
  localize := by
    intro y z h
    rw [μ.cond_congr S (bit e) h, D₀.localize (update_eqOn h e false),
      D₀.localize (update_eqOn h e true), D₁.localize (update_eqOn h e false),
      D₁.localize (update_eqOn h e true)]
  anti := by
    intro y z h
    apply neg_le_neg_iff.mp
    rw [← coupled_neg, ← coupled_neg]
    apply coupled_mono (μ.cond_bit_mem S x e) (μ.cond_bit_mem S y e)
      (μ.cond_mono S _ (bit_nonneg e) (bit_mono e) h)
    · exact neg_le_neg (D₀.anti (update_le h e le_rfl))
    · exact neg_le_neg (D₀.anti (update_le h e le_rfl))
    · exact neg_le_neg (D₁.anti (update_le h e le_rfl))
    · exact neg_le_neg (D₁.anti (update_le h e le_rfl))
    · exact neg_le_neg (D₀.anti (update_le le_rfl e (by decide : false ≤ true)))
    · exact neg_le_neg (D₁.anti (update_le le_rfl e (by decide : false ≤ true)))
  mono := by
    intro y z h
    dsimp only
    rw [μ.cond_split f y he, μ.cond_split f z he, ← coupled_add_second, ← coupled_add_second]
    apply coupled_mono (μ.cond_bit_mem S x e) (μ.cond_bit_mem S y e)
      (μ.cond_mono S _ (bit_nonneg e) (bit_mono e) h)
    · exact D₀.mono (update_le h e le_rfl)
    · exact D₀.mono (update_le h e le_rfl)
    · exact D₁.mono (update_le h e le_rfl)
    · exact D₁.mono (update_le h e le_rfl)
    · exact D₀.mono (update_le le_rfl e (by decide : false ≤ true))
    · exact D₁.mono (update_le le_rfl e (by decide : false ≤ true))

theorem cond_local {a : E → Bool} (D : Transcript μ (insert e S) f a)
    (y : E → Bool) (he : e ∉ S) :
    μ.cond S D.d y =
      (1 - μ.cond S (bit e) y) * D.d (update y e false) +
        μ.cond S (bit e) y * D.d (update y e true) := by
  rw [μ.cond_split _ _ he]
  congr 2
  · exact μ.cond_const_on _ D.d _ _ (fun _ h => (D.localize h).symm)
  · exact μ.cond_const_on _ D.d _ _ (fun _ h => (D.localize h).symm)

theorem step_bound (he : e ∉ S) (hf : 0 ≤ f) (hm : Monotone f) :
    (1 - μ.cond S (bit e) x) * μ.avg D₀.d + μ.cond S (bit e) x * μ.avg D₁.d ≤
      μ.avg (step he D₀ D₁).d + μ.cov f (bit e) := by
  let p := μ.cond S (bit e) x
  have aux := μ.avg_mono
    (f := fun y => (1-p)*μ.cond S D₀.d y + p*μ.cond S D₁.d y)
    (g := fun y => (step he D₀ D₁).d y +
      (μ.cond S (fun z => f z * bit e z) y - μ.cond S f y * μ.cond S (bit e) y))
    (fun y => by
      rw [cond_local D₀ y he, cond_local D₁ y he, μ.cond_cov_eq f y he]
      have hle : update y e false ≤ update y e true := update_le le_rfl e (by decide)
      exact independent_le_coupled (μ.cond_bit_mem S x e) (μ.cond_bit_mem S y e)
        (D₀.anti hle) (D₁.anti hle) (D₁.mono hle))
  simp only [avg_add, avg_mul, avg_sub, avg_cond] at aux
  exact aux.trans (add_le_add le_rfl (sub_le_sub_left
    (μ.avg_cond_mul S _ _ hf (bit_nonneg e) hm (bit_mono e)) _))

end Transcript
end TFIMCKG.Sharpness.Law
