module

public import TFIMCKG.NewResults.Glue.Family

/-!
# Gluing with all vertical bonds open

Appendix J.7.1, p. 131, L5217–5229. At zero field every rod is open
by convention. A projected contact then joins two space-time visits
deterministically. The result holds for every law with this support,
without evaluating the finite temporal coupling at zero.
-/

public section
namespace TFIMCKG.Glue
open scoped Classical

variable {R E : Type} [Fintype R] {M m : ℕ} (s d : E → R)
  (D D' : GraphFKEdge R E M → Bool) (H A X Y : Set (GraphFKVertex R M))
  (paths : (GraphFKEdge R E M → Bool) → Set (List (GraphFKVertex R M)))

/-- The crossing component meets a source portion on an open rod. -/
theorem allVertical_no_failure (hm : 1 ≤ m) (hd : D ≤ D')
    (hvert : ∀ v ∈ H, ∀ t, D (.inr (v.1,t)) = true)
    (U : GraphFKEdge R E M → Bool) (hop : allVertical Finset.univ U) :
    ¬ rodGlueFailure s d D D' H A X Y m U := by
  rintro ⟨⟨u,hu,v,hv,hc⟩,hb,hfail⟩
  obtain ⟨Q,x,hp,ht,_⟩ := hb ∅ hm
  let C := {w | fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) (U ⊓ D) u w}
  have hpath : Via (graphFKSrc s) (graphFKDst d) (U ⊓ D) C u v := by
    refine ⟨Relation.EqvGen.refl _,hc,fkIntrinsicConnected_retain hc ?_⟩
    intro e he hs
    refine Bool.and_eq_true_iff.mpr ⟨he,decide_eq_true ⟨hs,?_⟩⟩
    exact Relation.EqvGen.trans _ _ _ hs (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩)
  obtain ⟨⟨z,i⟩,hq,⟨w,j⟩,hw,(he : z = w)⟩ := ht C ⟨u,hu,v,hv,hpath⟩
  subst w
  obtain ⟨p,hp',hpx⟩ := hp.prefixPath
  have hle : U ⊓ D ≤ U ⊓ D' := inf_le_inf_left U hd
  have hbridge := completeRod_connected s d (U ⊓ D) (a := z)
    (fun t => Bool.and_eq_true_iff.mpr
      ⟨hop z (Finset.mem_univ _) t,hvert _ (hp.inside hq) t⟩) j i
  apply hfail
  exact ⟨u,hu,⟨v,hv,hpath.mono (Set.subset_univ _)⟩,p,hp',.trans _ _ _
    (fkIntrinsicConnected_mono hle (.trans _ _ _ hw
      (.trans _ _ _ hbridge (hp.part _ hq).symm.connected))) hpx.symm.connected⟩

/-- A positive hitting number rules out failure pointwise in the zero-field convention. -/
theorem allVertical_no_familyFailure (hm : 1 ≤ m) (hd : D ≤ D')
    (hvert : ∀ v ∈ H, ∀ t, D (.inr (v.1,t)) = true)
    (U : GraphFKEdge R E M → Bool) (hop : allVertical Finset.univ U)
    (hv : Constrained (graphFKSrc s) (graphFKDst d) Prod.fst
      (U ⊓ D) (U ⊓ D') A X Y H (paths U)) :
    ¬ familyFailure s d D D' A X Y paths m U :=
  fun h => allVertical_no_failure s d D D' H A X Y hm hd hvert U hop
    (h.to_rodGlueFailure hv)

variable [Fintype (GraphFKEdge R E M → Bool)] (μ : (GraphFKEdge R E M → Bool) → ℝ)

private theorem mass_zero {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (F : Ω → Prop)
    (h : ∀ u, w u ≠ 0 → ¬ F u) : orderedMeasuredEventMass w F = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : w u = 0
  · simp [hu]
  exact ite_eq_right (h u hu)

/-- Every law supported on vertically complete configurations gives zero failure mass. -/
theorem rodGlue_allVertical (hμ : ∀ U, μ U ≠ 0 → allVertical Finset.univ U)
    (hm : 1 ≤ m) (hd : D ≤ D')
    (hvert : ∀ v ∈ H, ∀ t, D (.inr (v.1,t)) = true) :
    orderedMeasuredEventMass μ (rodGlueFailure s d D D' H A X Y m) = 0 :=
  mass_zero μ _ fun U hU => allVertical_no_failure s d D D' H A X Y hm hd hvert U (hμ U hU)

/-- The event of (J.30) has mass zero. Path constraints are needed only on the support. -/
theorem rodGlue_family_allVertical (hμ : ∀ U, μ U ≠ 0 → allVertical Finset.univ U)
    (hm : 1 ≤ m) (hd : D ≤ D')
    (hvert : ∀ v ∈ H, ∀ t, D (.inr (v.1,t)) = true)
    (hv : ∀ U, μ U ≠ 0 → Constrained (graphFKSrc s) (graphFKDst d) Prod.fst
      (U ⊓ D) (U ⊓ D') A X Y H (paths U)) :
    orderedMeasuredEventMass μ (familyFailure s d D D' A X Y paths m) = 0 :=
  mass_zero μ _ fun U hU =>
    allVertical_no_familyFailure s d D D' H A X Y paths hm hd hvert U (hμ U hU) (hv U hU)

/-- The zero-field specialization of (J.30), under the all-open convention. -/
theorem rodGlue_family_zero (K : ℝ) (hμ : ∀ U, μ U ≠ 0 → allVertical Finset.univ U)
    (hm : 1 ≤ m) (hd : D ≤ D')
    (hvert : ∀ v ∈ H, ∀ t, D (.inr (v.1,t)) = true)
    (hv : ∀ U, μ U ≠ 0 → Constrained (graphFKSrc s) (graphFKDst d) Prod.fst
      (U ⊓ D) (U ⊓ D') A X Y H (paths U)) :
    orderedMeasuredEventMass μ (familyFailure s d D D' A X Y paths m) ≤
      32 * Real.exp (8*K) / m := by
  rw [rodGlue_family_allVertical s d D D' H A X Y paths μ hμ hm hd hvert hv]
  positivity

end TFIMCKG.Glue
