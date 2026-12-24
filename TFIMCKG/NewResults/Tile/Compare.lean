module

public import TFIMCKG.NewResults.Tile.Mirror
public import TFIMCKG.NewResults.Tile.Switch

/-!
# The reflected and separated inequalities of (J.28)

Free spins, arbitrary port sources, including sources of odd size.
The statement compares both unnormalized parity weights and
correlations normalized by the same free tile. See L5174–5180.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V E I : Type} (s d : E → V) {J : E → ℝ}

/-- A plane of reflection for the active edges of the free graph.
The strict far side excludes the plane itself. -/
structure TileMirror (J : E → ℝ) (r : Equiv.Perm V) (R : V → Prop) : Prop where
  invol : Function.Involutive r
  mirror : ∃ σ : Equiv.Perm E, (∀ e, J (σ e) = J e) ∧
    (∀ e, J e ≠ 0 → (s (σ e) = r (s e) ∧ d (σ e) = r (d e)) ∨
      (s (σ e) = r (d e) ∧ d (σ e) = r (s e)))
  side : ∀ v, R (r v) ↔ ¬ R v ∧ r v ≠ v
  bonds : ∀ e, J e ≠ 0 →
    (¬ R (s e) ∧ ¬ R (d e)) ∨ (¬ R (r (s e)) ∧ ¬ R (r (d e)))

variable [Fintype E] [Fintype V] {r : Equiv.Perm V} {R : V → Prop}

theorem sourceParityMass_partition (J : E → ℝ) (A : V → SimonBit) :
    (∑ x : SpinConfig V, disorderedIsingWeight s d J 0 x * (∏ v, simonChar (x v) (A v))) =
      ((∏ e, Real.cosh (J e)) * 2^Fintype.card V) * simonSourceSum s d (Real.tanh ∘ J) A := by
  refine Eq.trans ?_ (simonSpinWeight_sourceExpansion s d J A)
  refine sum_congr rfl fun x _ => ?_
  simp only [disorderedIsingWeight,Pi.zero_apply,zero_mul,sum_const_zero,Real.exp_zero,mul_one]
  rw [mul_comm]

/-- Joint, straight and separated weights without divisions. -/
theorem TileMirror.compare (h : TileMirror s d J r R) (hJ : 0 ≤ J)
    (A B : V → SimonBit) (hA : ∀ v, R v → A v = 0) (hB : ∀ v, R v → B v = 0) :
    let H := simonSourceSum s d (Real.tanh ∘ J)
    H (A+B ∘ r) ≤ H (A+B) ∧ H B * H A ≤ H 0 * H (A+B ∘ r) := by
  intro H
  obtain ⟨σ,hσ,he⟩ := h.mirror
  have hp : 0 < (∏ e, Real.cosh (J e)) * 2^Fintype.card V :=
    mul_pos (prod_pos fun _ _ => Real.cosh_pos _) (by positivity)
  have hl := sum_disorderedIsingWeight_simonChar_reflect_le s d hJ r h.invol σ hσ he R
    h.side h.bonds A B hA hB
  have hr := sum_disorderedIsingWeight_simonChar_reflect s d r σ hσ he B
  rw [sourceParityMass_partition,sourceParityMass_partition] at hl hr
  have heq : H (B ∘ r) = H B := mul_left_cancel₀ hp.ne' hr
  refine ⟨(mul_le_mul_iff_right₀ hp).mp hl,?_⟩
  rw [← heq]
  exact (sourceParityMass_sandwich s d A (B ∘ r) hJ).2

/-- Free correlation with a binary insertion at every source site. -/
def tileCorrelation (J : E → ℝ) (A : V → SimonBit) :=
  simonSourceSum s d (Real.tanh ∘ J) A / simonSourceSum s d (Real.tanh ∘ J) 0

theorem TileMirror.correlation (h : TileMirror s d J r R) (hJ : 0 ≤ J)
    (A B : V → SimonBit) (hA : ∀ v, R v → A v = 0) (hB : ∀ v, R v → B v = 0) :
    let G := tileCorrelation s d J
    G (A+B ∘ r) ≤ G (A+B) ∧ G A * G B ≤ G (A+B ∘ r) := by
  obtain ⟨hl,hr⟩ := h.compare s d hJ A B hA hB
  have hp : 0 < simonSourceSum s d (Real.tanh ∘ J) 0 :=
    (sum_cycleMass_pos s d J).trans_eq (sum_cycleMass_eq_source s d J)
  refine ⟨div_le_div_of_nonneg_right hl hp.le,?_⟩
  dsimp only [tileCorrelation]
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos hp hp) hp,mul_comm _ (simonSourceSum _ _ _ B),
    ← mul_assoc (simonSourceSum _ _ _ (A+B ∘ r)), mul_comm (simonSourceSum _ _ _ (A+B ∘ r)) (simonSourceSum _ _ _ 0)]
  exact mul_le_mul_of_nonneg_right hr hp.le

variable [Fintype I]

omit [Fintype E] [Fintype V] in
theorem binaryFiberSum_mem_range (p : I → V) (x : I → SimonBit) (v : V)
    (hv : binaryFiberSum p x v ≠ 0) : v ∈ Set.range p := by
  rw [binaryFiberSum_apply] at hv
  obtain ⟨i,hi,_⟩ := exists_ne_zero_of_sum_ne_zero hv
  exact ⟨i,(mem_filter.mp hi).2⟩

omit [Fintype E] [Fintype V] in
theorem binaryFiberSum_involutive (p q : I → V) (x : I → SimonBit)
    (hr : Function.Involutive r) (hpq : ∀ i, r (p i) = q i) :
    binaryFiberSum q x = (binaryFiberSum p x) ∘ r := by
  funext v
  rw [Function.comp_apply,binaryFiberSum_apply,binaryFiberSum_apply]
  have he (i : I) : q i = v ↔ p i = r v := by
    rw [← hpq i]
    exact ⟨fun h => (hr _).symm.trans (congrArg r h),fun h => (congrArg r h).trans (hr _)⟩
  simp only [sum_filter,he]

/-- Compare arbitrary incoming and outgoing port lists on one tile. -/
theorem TileMirror.ports (h : TileMirror s d J r R) (hJ : 0 ≤ J)
    (p q q' : I → V) (hp : ∀ i, ¬ R (p i)) (hq : ∀ i, ¬ R (q i))
    (hr : ∀ i, r (q i) = q' i) (X Y : I → Bool) :
    let H := simonSourceSum s d (Real.tanh ∘ J)
    let A := binaryFiberSum p (binaryBit ∘ X)
    let B := binaryFiberSum q (binaryBit ∘ Y)
    let B' := binaryFiberSum q' (binaryBit ∘ Y)
    H (A+B') ≤ H (A+B) ∧ H B * H A ≤ H 0 * H (A+B') := by
  intro H A B B'
  have hu (q : I → V) (ht : ∀ i, ¬ R (q i)) (Z : I → Bool) (v : V) (hv : R v) :
      binaryFiberSum q (binaryBit ∘ Z) v = 0 := by
    by_contra hn
    obtain ⟨i,rfl⟩ := binaryFiberSum_mem_range q _ v hn
    exact ht i hv
  have he : B' = B ∘ r := binaryFiberSum_involutive q q' _ h.invol hr
  rw [he]
  exact h.compare s d hJ A B (hu p hp X) (hu q hq Y)

end TFIMCKG
