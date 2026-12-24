module

public import TFIMCKG.NewResults.Wire.Hits

/-!
# Disjoint trials for a flagged hit

Appendix J.9.3, p. 140, L5391–5396. Wire one of the boxes met by
an escaping component in a configuration with no flagged hit at the
prescribed centers. The output determines which box was wired, so the
sum of the output probabilities is at most one.
-/

public section
namespace TFIMCKG.Wire
open Glue
open scoped Classical

/-- Count mutually exclusive tests in a single sample of the donor support. -/
theorem sum_donorMass_le_one_of_disjoint {I V E : Type} [Fintype I] [Fintype E]
    (s d : E → V) {J : E → ℝ} (hJ : 0 ≤ J) (A : I → (E → Bool) → Prop)
    (h : ∀ U i j, A i U → A j U → i = j) :
    ∑ i, donorMass s d J (A i) ≤ 1 := by
  rw [sum_donorMass_eq_card]
  have hn := jointDonorWeight_nonneg s d J hJ
  refine div_le_one_of_le₀ (Finset.sum_le_sum fun t _ => ?_)
    (Finset.sum_nonneg fun t _ => hn t)
  have hc : (Finset.univ.filter fun i => A i (t.1 ⊔ t.2)).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj =>
      h _ i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  exact mul_le_of_le_one_left (hn t) (by exact_mod_cast hc)

variable {w n M m r t : ℕ} [NeZero w] [NeZero n] {K g : ℝ} {z : CylinderVertex w n}

/-- The finite trial bound for arbitrary disjoint windows inside a
common observation window. Only the trial radius enters the price. -/
theorem sum_trials (hK : 0 < K) (hg : 0 < g) (hw : 2 ≤ w) (hn : 2 ≤ n) (hM : 1 ≤ M)
    (c : Fin m → CylinderVertex w n)
    (hdis : Pairwise fun i j => Disjoint (window M (c i) r) (window M (c j) r))
    (hsub : ∀ i, window M (c i) r ⊆ window M z t) :
    ∑ i, toll K g r * law K g (fun U : CylinderShape w n M =>
      (∀ j, ¬ Hit z t (c j) U) ∧ ∃ x ∈ window M (c i) r,
        Escapes (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U (window M z t) x) ≤ 1 := by
  let B (i : Fin m) (W : CylinderShape w n M) :=
    Solid (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) W (window M (c i) r) ∧
    Hit z t (c i) W ∧
    ∀ j, Hit z t (c j) W → ¬ To (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) W
      (Set.univ \ window M (c i) r) (c j,0) (window M z t)ᶜ
  refine le_trans (b := ∑ i, law K g (B i)) (Finset.sum_le_sum ?_) ?_
  · intro i _
    apply wire_disk hK hg hw hn hM (c i) r
    rintro U W ⟨hmiss,he⟩ ha hs hf
    exact ⟨hs,hit_of_wire (hsub i) he ha hs hf,
      fun j hj hv => hmiss j (hj.of_avoiding ha hv)⟩
  refine sum_donorMass_le_one_of_disjoint _ _ (nonneg hK hg) B ?_
  intro W i j hi hj
  by_contra hij
  have h := hi.1.escapes_avoiding_or hj.1 (hdis hij) (hsub i) (hsub j)
    (self_mem_window _ _ 0) (self_mem_window _ _ 0) hi.2.1.2
  exact h.elim (hj.2.2 i hi.2.1) (hi.2.2 j hj.2.1)

end TFIMCKG.Wire
