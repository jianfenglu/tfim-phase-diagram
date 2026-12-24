module

public import TFIMCKG.NewResults.Blocks.Condition

/-!
# Conditional block Poincaré inequalities on a finite grid

Appendix K.4.2, L5670–5674. The right side uses any predictors off
the individual sites. Summing over all sites at every node costs at
most two per split, independently of the overlap width.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]

def blockError (f : (I → Y) → ℝ) (p : I → (I → Y) → ℝ) (z : I → Y) :=
  ∑ i, (f z - p i z)^2

omit [DecidableEq I] [Fintype Y] in
theorem blockError_nonneg (f : (I → Y) → ℝ) (p : I → (I → Y) → ℝ) (z : I → Y) :
    0 ≤ blockError f p z := Finset.sum_nonneg fun _ _ => sq_nonneg _

def BlockPoincare (w : (I → Y) → ℝ) (S : Finset I) (C : ℝ) : Prop :=
  ∀ (f : (I → Y) → ℝ) (p : I → (I → Y) → ℝ),
    (∀ i x y, (∀ j, j ≠ i → x j = y j) → p i x = p i y) →
      BlockControl w f (blockError f p) S C

variable {S U V : Finset I} {w : (I → Y) → ℝ} {C D : ℝ}

theorem BlockPoincare.mono (h : BlockPoincare w S C)
    (hw : ∀ z, 0 < w z) (hCD : C ≤ D) : BlockPoincare w S D :=
  fun f p hp => (h f p hp).mono (fun z => (hw z).le) (blockError_nonneg f p) hCD

theorem blockPoincare_one (hw : ∀ z, 0 < w z) (hS : S.card ≤ 1) :
    BlockPoincare w S 1 := by
  intro f p hp η
  rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · refine ⟨f η, ?_⟩
    simp only [Finset.piecewise_empty,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,Finset.sum_const_zero,one_mul]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (hw _).le (blockError_nonneg _ _ _)
  refine ⟨p i η, ?_⟩
  rw [one_mul]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hw _).le
  have he : p i (S.piecewise z η) = p i η := hp _ _ _ fun j hj =>
    Finset.piecewise_eq_of_notMem _ _ _ fun h => hj (Finset.card_le_one.mp hS j h i hi)
  rw [← he]
  exact Finset.single_le_sum (f := fun j => (f (S.piecewise z η) - p j (S.piecewise z η))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

variable [DecidableEq Y]

theorem BlockPoincare.split (hU : U ⊆ S) (hV : V ⊆ S)
    (h₁ : BlockPoincare w (S \ U) C) (h₂ : BlockPoincare w (S \ V) C)
    (hw : ∀ z, 0 < w z) (hD : 1 ≤ D) (hc : BlockCross w S U V D) :
    BlockPoincare w S (12 * D * C) :=
  fun f p hp => BlockControl.split hU hV (h₁ f p hp) (h₂ f p hp) hw hD hc

/-- Iterate cuts which separate off a single variable. A uniform
one-site cost suffices for all bounded leaves of the recursion. -/
theorem blockPoincare_of_singletons (hw : ∀ z, 0 < w z) (hD : 1 ≤ D)
    (hc : ∀ T ⊆ S, ∀ i ∈ T, BlockCross w T {i} (T.erase i) D) :
    BlockPoincare w S ((12*D)^S.card) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using blockPoincare_one (S := ∅) hw (by simp)
  | @insert i S hi ih =>
    have h₁ : BlockPoincare w (insert i S \ {i}) ((12*D)^S.card) := by
      rw [Finset.sdiff_singleton_eq_erase,Finset.erase_insert hi]
      exact ih (fun T hT => hc T (hT.trans (Finset.subset_insert _ _)))
    have h₂ : BlockPoincare w (insert i S \ S) ((12*D)^S.card) := by
      refine (blockPoincare_one hw ?_).mono hw (one_le_pow₀ (by linarith))
      rw [Finset.insert_sdiff_of_notMem _ hi]
      simp
    have h := hc _ (Finset.Subset.refl _) i (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert hi] at h
    rw [Finset.card_insert_of_notMem hi,pow_succ']
    exact BlockPoincare.split (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      (Finset.subset_insert _ _) h₁ h₂ hw hD h

end TFIMCKG
