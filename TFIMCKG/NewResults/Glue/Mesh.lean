module

public import TFIMCKG.NewResults.Glue.Patch
public import TFIMCKG.NewResults.Glue.Refresh

/-!
# A physical rod modification in a masked mesh

Appendix J.7.3, p. 132 L5244–5248. Each incoming bridge is retained
with its original time label. The chosen rod is complete in the mask,
so the new vertical connections stay entirely within that rod.
-/

public section
namespace TFIMCKG.Glue
open scoped Classical

variable {R E : Type} {M : ℕ} (s d : E → R)
  (D U : GraphFKEdge R E M → Bool) (z : R) (G : Set (GraphFKEdge R E M))

private theorem incident_spatial {j : E × Fin (M+1)}
    (h : incident (graphFKSrc s) (graphFKDst d) Prod.fst z
      (.inl j : GraphFKEdge R E M)) : s j.1 = z ∨ d j.1 = z :=
  h.elim (fun hs => Or.inl hs.1) (fun hd => Or.inr hd.1)

/-- The retained timed bridges are incident and open before masking. -/
theorem refreshRod_retained
    (hG : Good (graphFKSrc s) (graphFKDst d) Prod.fst (U ⊓ D) z G) :
    ∀ j ∈ Sum.inl ⁻¹' G, U (.inl j) = true ∧ (s j.1 = z ∨ d j.1 = z) := by
  intro j hj
  obtain ⟨hu,hi⟩ := hG (.inl j) hj
  exact ⟨(Bool.and_eq_true_iff.mp hu).1,incident_spatial s d z hi⟩

/-- Refreshing the actual mesh and then reapplying the domain mask realizes
the patch with precisely the specified incident labels. -/
theorem refreshRod_patch (hD : ∀ t, D (.inr (z,t)) = true)
    (hG : Good (graphFKSrc s) (graphFKDst d) Prod.fst (U ⊓ D) z G) :
    Patch (graphFKSrc s) (graphFKDst d) Prod.fst (U ⊓ D)
      (refreshRod s d z (Sum.inl ⁻¹' G) U ⊓ D) z G := by
  constructor
  · rintro (j | ⟨a,t⟩) hs hd
    · change s j.1 ≠ z at hs
      change d j.1 ≠ z at hd
      rw [Pi.inf_apply, Pi.inf_apply, refreshRod_inl, ite_eq_right (not_or.mpr ⟨hs,hd⟩)]
    change a ≠ z at hs
    rw [Pi.inf_apply, Pi.inf_apply, refreshRod_inr, ite_eq_right hs]
  · rintro ⟨a,i⟩ ⟨b,j⟩ ha hb
    change a = z at ha
    change b = z at hb
    subst a
    subst b
    refine ⟨rfl,rfl,completeRod_connected s d _ (fun t => ?_) i j⟩
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨by simp,hD t⟩,decide_eq_true ⟨rfl,rfl⟩⟩
  rintro (j | ⟨a,t⟩) hi
  · rw [Pi.inf_apply, refreshRod_inl, ite_eq_left (incident_spatial s d z hi)]
    constructor
    · exact fun h => of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    exact fun hj => Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hj,(Bool.and_eq_true_iff.mp (hG _ hj).1).2⟩
  exact (hi.elim (fun h => h.2 h.1) (fun h => h.2 h.1)).elim

end TFIMCKG.Glue
