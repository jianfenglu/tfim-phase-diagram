module

public import TFIMCKG.NewResults.Annulus.Spectator
public import TFIMCKG.OrderedFKDomainEvent

/-!
# Embeddings defined on the active bonds

A zero coupling never gives an open bond. Consequently an arbitrary
choice of labels off the active set is harmless in an upper bound on
a decreasing test. The twist calculation also admits a separate set
of unused spectator spins.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V W E F : Type} [Fintype V] [Fintype E] (s d : E → V) {J : E → ℝ}

theorem fkFreeAverage_restrict_edges (A : E → Prop) [DecidablePred A]
    (h : ∀ e, ¬ A e → J e = 0) (G : (Subtype A → Bool) → ℝ) :
    fkFreeAverage s d J (fun U => G (U ∘ Subtype.val)) =
      fkFreeAverage (s ∘ Subtype.val) (d ∘ Subtype.val) (J ∘ Subtype.val) G := by
  let v : V ⊕ Empty ≃ V := Equiv.sumEmpty V Empty
  let e := Equiv.sumCompl A
  let S (b : E → V) := (Sum.inl ∘ b ∘ Subtype.val :
    {j : E // ¬ A j} → V ⊕ Empty)
  rw [← orderedFKFreeAverage_zero_extension _ _ _ (S s) (S d) G]
  symm
  refine orderedFKAverage_iso v e _ _ _ _ _ _ ?_ ?_ _ _ (fun _ => rfl)
  · rintro (i|i) <;> exact .inl ⟨rfl,rfl⟩
  · rintro (i|i)
    · rfl
    exact (h i.1 i.2).symm

theorem fkFreeBondMarginal_active {U : E → Bool}
    (h : fkFreeBondMarginal s d J U ≠ 0) (e : E) (he : U e = true) : J e ≠ 0 := by
  intro hz
  apply h
  rw [fkFreeBondMarginal,fkFreeBondWeight_eq_two_pow_clusters]
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ e) ?_)
  simp [he,hz]

variable [Fintype W] [Fintype F] (s' d' : F → W) {K : F → ℝ}
  (f : V ↪ W) (e : E → F) (A : E → Prop) (hi : Set.InjOn e {i | A i})

include hi in
theorem fkFreeAverage_active_le (hK : 0 ≤ K) (hz : ∀ i, ¬ A i → J i = 0)
    (hJ : ∀ i, A i → J i = K (e i))
    (he : ∀ i, A i →
      (s' (e i) = f (s i) ∧ d' (e i) = f (d i)) ∨
      (s' (e i) = f (d i) ∧ d' (e i) = f (s i)))
    (G : (E → Bool) → ℝ) (hm : Antitone G) (h1 : ∀ U, G U ≤ 1) :
    fkFreeAverage s' d' K (fun U => G (U ∘ e)) ≤ fkFreeAverage s d J G := by
  let b : Subtype A ↪ F := ⟨fun i => e i,fun i j hij => Subtype.ext (hi i.2 j.2 hij)⟩
  let off (x : Subtype A → Bool) (i : E) := if h : A i then x ⟨i,h⟩ else false
  have ho : Monotone off := by
    intro x y h i
    simp only [off]
    split
    · exact h _
    exact le_rfl
  have ht := orderedFKAverage_injective_decreasing f b (s ∘ Subtype.val) (d ∘ Subtype.val)
    s' d' (J ∘ Subtype.val) K (fun i => (he i i.2).imp
      (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => ⟨h.2.symm,h.1.symm⟩))
    (fun i => hJ i i.2) hK (G ∘ off) (hm.comp_monotone ho) (fun x => h1 _)
  rw [← fkFreeAverage_restrict_edges s d A hz] at ht
  refine le_trans ?_ (ht.trans_eq ?_)
  · refine div_le_div_of_nonneg_right (sum_le_sum fun U _ => ?_) (fkFreePartition_pos _ _ _ hK).le
    refine mul_le_mul_of_nonneg_left (hm ?_) (fkFreeBondMarginal_nonneg _ _ _ hK _)
    intro i
    simp only [off]
    split
    · exact le_rfl
    exact bot_le
  unfold fkFreeAverage
  refine congrArg (· / _) (sum_congr rfl fun U _ => ?_)
  by_cases hu : fkFreeBondMarginal s d J U = 0
  · simp [hu]
  have hx : off (U ∘ Subtype.val) = U := by
    funext i
    by_cases h : A i
    · simp [off,h]
    have hn : U i ≠ true := fun h' => fkFreeBondMarginal_active s d hu i h' (hz i h)
    simp [off,h,Bool.eq_false_iff.mpr hn]
  simp only [Function.comp_apply,hx]

include hi in
theorem signedRatio_active_le [DecidableEq V] [DecidableEq W]
    (hJ : 0 ≤ J) (hK : 0 ≤ K) (hJK : ∀ i, A i → J i ≤ K (e i))
    (p : E → Bool) (q : F → Bool)
    (he : ∀ i, A i → p i = q (e i) ∧
      ((s' (e i) = f (s i) ∧ d' (e i) = f (d i)) ∨
       (s' (e i) = f (d i) ∧ d' (e i) = f (s i)))) :
    signedRatio s' d' K q ≤ signedRatio s d (fun i => if A i then J i else 0) p := by
  rw [signedRatio_restrict_edges]
  let b : Subtype A ↪ F := ⟨fun i => e i,fun i j hij => Subtype.ext (hi i.2 j.2 hij)⟩
  exact signedRatio_embedding_le _ _ _ _ f b (fun i => hJ i) hK (fun i => hJK i i.2)
    (p ∘ Subtype.val) q (fun i _ => he i i.2)

end TFIMCKG
