module

public import TFIMCKG.NewResults.Blocks.Core
public import TFIMCKG.DisorderedIsingBoundaryResponse
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Finset.Pi

/-!
# Conditional estimates on finite blocks

Appendix K.4.2, L5662–5674. All sums run over full arrays of rods.
Fixing the exterior by substitution multiplies both sides by the same
number of extensions. A coordinate exchange integrates out the child
variables while leaving its exclusive core fixed.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {I Y : Type} [DecidableEq I]

/-- Exchange the coordinates in a chosen set between two configurations. -/
def blockExchange (S : Finset I) : ((I → Y) × (I → Y)) ≃ ((I → Y) × (I → Y)) :=
  let swap := fun p : (I → Y) × (I → Y) => (S.piecewise p.2 p.1, S.piecewise p.1 p.2)
  have h : Function.Involutive swap := by
    intro p
    ext i <;> by_cases hi : i ∈ S <;> simp [swap,Finset.piecewise,hi]
  ⟨swap,swap,h,h⟩

variable [Fintype I] [Fintype Y]

theorem sum_blockExchange (S : Finset I) (F : (I → Y) → (I → Y) → ℝ) :
    (∑ x, ∑ y, F (S.piecewise y x) (S.piecewise x y)) = ∑ x, ∑ y, F x y := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (blockExchange S) _ _ (fun _ => rfl)

theorem sum_block_resample (S : Finset I) (F : (I → Y) → ℝ) :
    (∑ x, ∑ y, F (S.piecewise y x)) =
      (Fintype.card (I → Y) : ℝ) * ∑ x, F x := by
  rw [sum_blockExchange S (fun x _ => F x), Finset.mul_sum]
  simp

/-- Uniform bound at every exterior assignment. For the Poincaré
inequality, e is a sum of squared single-site prediction errors. -/
def BlockControl (w f e : (I → Y) → ℝ) (S : Finset I) (C : ℝ) : Prop :=
  ∀ η : I → Y, ∃ c : ℝ,
    (∑ z, w (S.piecewise z η) * (f (S.piecewise z η) - c)^2) ≤
      C * ∑ z, w (S.piecewise z η) * e (S.piecewise z η)

variable {S U : Finset I} {w f e : (I → Y) → ℝ} {C D : ℝ}

theorem BlockControl.mono (h : BlockControl w f e S C) (hw : ∀ z, 0 ≤ w z)
    (he : ∀ z, 0 ≤ e z) (hCD : C ≤ D) : BlockControl w f e S D := by
  intro η
  obtain ⟨c,hc⟩ := h η
  exact ⟨c,hc.trans (mul_le_mul_of_nonneg_right hCD
    (Finset.sum_nonneg fun _ _ => mul_nonneg (hw _) (he _)))⟩

/-- Integrate the child estimate over the fixed core U. The resulting
predictor reads only U, and the two integrals have the same multiplicity. -/
theorem BlockControl.condition (h : BlockControl w f e (S \ U) C) (hU : U ⊆ S)
    (η : I → Y) :
    ∃ g : (↥U → Y) → ℝ,
      (∑ z, w (S.piecewise z η) * (f (S.piecewise z η) - g (U.restrict z))^2) ≤
        C * ∑ z, w (S.piecewise z η) * e (S.piecewise z η) := by
  let T := S \ U
  let R (z : I → Y) := S.piecewise z η
  let fill (a : ↥U → Y) (i : I) := if hi : i ∈ U then a ⟨i,hi⟩ else η i
  choose g hg using fun a => h (fill a)
  let F (z : I → Y) := w (R z) * (f (R z) - g (U.restrict z))^2
  let G (z : I → Y) := w (R z) * e (R z)
  have he (x y : I → Y) :
      R (T.piecewise y x) = T.piecewise y (fill (U.restrict x)) := by
    funext i
    by_cases hi : i ∈ U
    · simp [R,T,fill,hi,hU hi,Finset.restrict]
    by_cases hs : i ∈ S <;> simp [R,T,fill,hi,hs]
  have hr (x y : I → Y) : U.restrict (T.piecewise y x) = U.restrict x := by
    funext i
    simp [Finset.restrict,T,i.property]
  have h₁ (x : I → Y) :
      (∑ y, F (T.piecewise y x)) ≤ C * ∑ y, G (T.piecewise y x) := by
    simp only [F,G,he,hr]
    exact hg (U.restrict x)
  have hc : 0 < (Fintype.card (I → Y) : ℝ) := by
    let _ : Nonempty (I → Y) := ⟨η⟩
    positivity
  refine ⟨g,le_of_mul_le_mul_left ?_ hc⟩
  change _ * (∑ z, F z) ≤ _ * (C * ∑ z, G z)
  rw [mul_left_comm _ C, ← sum_block_resample T F, ← sum_block_resample T G,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => h₁ x

variable [DecidableEq Y]

/-- Multiplicative cross ratio of the two exclusive core marginals,
uniform over fixed exterior values. -/
def BlockCross (w : (I → Y) → ℝ) (S U V : Finset I) (D : ℝ) : Prop :=
  ∀ η : I → Y,
    let H := blockMass (fun z => w (S.piecewise z η)) U.restrict V.restrict
    ∀ a a' b b', H a b' * H a' b ≤ D * H a b * H a' b'

theorem BlockControl.split {V : Finset I} (hU : U ⊆ S) (hV : V ⊆ S)
    (h₁ : BlockControl w f e (S \ U) C) (h₂ : BlockControl w f e (S \ V) C)
    (hw : ∀ z, 0 < w z) (hD : 1 ≤ D) (hc : BlockCross w S U V D) :
    BlockControl w f e S (12 * D * C) := by
  intro η
  let _ : Nonempty (I → Y) := ⟨η⟩
  obtain ⟨g,hg⟩ := h₁.condition hU η
  obtain ⟨k,hk⟩ := h₂.condition hV η
  obtain ⟨c, h⟩ := exists_sq_error_le_of_block_cross (fun z => w (S.piecewise z η))
    (fun z => hw _) U.restrict V.restrict D hD (hc η) (fun z => f (S.piecewise z η)) g k
  refine ⟨c, h.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add hg hk) (by linarith : 0 ≤ 6*D)).trans_eq
    (by ring)

end TFIMCKG
