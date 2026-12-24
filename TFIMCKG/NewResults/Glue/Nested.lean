module

public import TFIMCKG.NewResults.Glue.Mesh

/-!
# One rod modification in two nested domains

Appendix J.7.1–3, pp. 131–133 L5217–5250. The incoming branch can
enter the chosen rod on a bridge available only in the larger domain.
If that bridge belongs to the smaller mask, it must already occur in
the retained set there.
-/

public section
namespace TFIMCKG.Glue

variable {R E : Type} {M : ℕ} (s d : E → R)
  (D D' U : GraphFKEdge R E M → Bool) (z : R)
  (G : Set (GraphFKEdge R E M)) (j : GraphFKEdge R E M)

private theorem refreshRod_insert_mask (hin : D j = true → j ∈ G) :
    refreshRod s d z (Sum.inl ⁻¹' insert j G) U ⊓ D =
      refreshRod s d z (Sum.inl ⁻¹' G) U ⊓ D := by
  by_cases hj : j ∈ G
  · rw [Set.insert_eq_of_mem hj]
  have hd : D j = false := Bool.eq_false_iff.mpr (mt hin hj)
  funext e
  by_cases he : e = j
  · simp [he,hd]
  rcases e with k | ⟨a,t⟩
  · rw [Pi.inf_apply,Pi.inf_apply,refreshRod_inl,refreshRod_inl]
    split
    · refine congrArg (fun b : Bool => b ⊓ D (.inl k)) (decide_eq_decide.mpr ?_)
      simp only [Set.mem_preimage,Set.mem_insert_iff,he,false_or]
    rfl
  rfl

/-- The same refreshed configuration realizes both patches, with the
incoming branch retained in the larger domain. -/
theorem nested_patch (hDD : D ≤ D') (hD : ∀ t, D (.inr (z,t)) = true)
    (hG : Good (graphFKSrc s) (graphFKDst d) Prod.fst (U ⊓ D) z G)
    (hj : (U ⊓ D') j = true ∧ incident (graphFKSrc s) (graphFKDst d) Prod.fst z j)
    (hin : D j = true → j ∈ G) :
    let W := refreshRod s d z (Sum.inl ⁻¹' insert j G) U
    Good (graphFKSrc s) (graphFKDst d) Prod.fst (U ⊓ D') z (insert j G) ∧
      Patch (graphFKSrc s) (graphFKDst d) Prod.fst (U ⊓ D) (W ⊓ D) z G ∧
      Patch (graphFKSrc s) (graphFKDst d) Prod.fst (U ⊓ D') (W ⊓ D') z (insert j G) := by
  intro W
  have hD' (t) : D' (.inr (z,t)) = true := Bool.le_iff_imp.mp (hDD _) (hD t)
  have hG' : Good (graphFKSrc s) (graphFKDst d) Prod.fst (U ⊓ D') z (insert j G) := by
    intro e he
    rcases Set.mem_insert_iff.mp he with rfl | he
    · exact hj
    have hsub : U ⊓ D ≤ U ⊓ D' := inf_le_inf_left U hDD
    exact ⟨Bool.le_iff_imp.mp (hsub e) (hG e he).1,(hG e he).2⟩
  refine ⟨hG',?_,refreshRod_patch s d D' U z (insert j G) hD' hG'⟩
  unfold W
  rw [refreshRod_insert_mask s d D U z G j hin]
  exact refreshRod_patch s d D U z G hD hG

end TFIMCKG.Glue
