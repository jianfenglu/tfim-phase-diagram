module
public import TFIMCKG.DisorderedRosterStageSupport
/-! All breadth-first cut indices can be selected together. A stage
occurs strictly before the next one because every depth less than the
horizon contains a padded scheduled address, independently of survival. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem disorderedBreadthFirst_stageClock {N n : ℕ} (depth : Fin N→ℕ)
    (hMono : Monotone depth) (hBound : ∀ i,depth i<n)
    (hEvery : ∀ j<n,∃ i,depth i=j) :
    ∃ stage : ℕ→ℕ, (∀ j,stage j ≤ N) ∧
      (∀ j (i : Fin N),i.val<stage j ↔ depth i<j) ∧
      StrictMonoOn stage (Set.Iic n) ∧ stage n=N := by
  let stage (j : ℕ) := (disorderedBreadthFirst_stageCut depth hMono j).choose
  have hSpec (j : ℕ) := (disorderedBreadthFirst_stageCut depth hMono j).choose_spec
  have hUpper (j : ℕ) : stage j ≤ N := (hSpec j).1
  have hCut (j : ℕ) (i : Fin N) : i.val<stage j ↔ depth i<j := (hSpec j).2 i
  refine ⟨stage,hUpper,hCut,?_,?_⟩
  · intro j hj l hl hjl
    have hjn : j<n := lt_of_lt_of_le hjl (show l ≤ n from hl)
    obtain ⟨i,hi⟩ := hEvery j hjn
    have h₁ : stage j ≤ i.val := by
      apply Nat.le_of_not_gt
      intro h
      have := (hCut j i).1 h
      omega
    have h₂ : i.val<stage l := (hCut l i).2 (by rw [hi];exact hjl)
    exact h₁.trans_lt h₂
  · apply Nat.le_antisymm (hUpper n)
    by_contra! h
    let i : Fin N := ⟨stage n,h⟩
    exact (Nat.lt_irrefl _) ((hCut n i).2 (hBound i))

theorem disorderedConcreteRoster_stageClock {b n k : ℕ} (hb : 0<b) (hk : 0<k)
    (e : Fin (Fintype.card (DisorderedForestAddress b n k))≃DisorderedForestAddress b n k)
    (hMono : Monotone (fun i=>disorderedGWAddressDepth b n (e i).2)) :
    ∃ stage : ℕ→ℕ, (∀ j,stage j ≤ Fintype.card (DisorderedForestAddress b n k)) ∧
      (∀ j i,i.val<stage j ↔ disorderedGWAddressDepth b n (e i).2<j) ∧
      StrictMonoOn stage (Set.Iic n) ∧ stage n=Fintype.card (DisorderedForestAddress b n k) := by
  apply disorderedBreadthFirst_stageClock _ hMono
  · intro i
    rw [←disorderedDecodeAddress_depth]
    exact (disorderedDecodeAddress b n (e i).2).1.isLt
  · intro j hj
    let q : Fin j→Fin b := fun _=>⟨0,hb⟩
    let u : DisorderedForestAddress b n k := (⟨0,hk⟩,disorderedGWAddressOf b n j hj q)
    refine ⟨e.symm u,?_⟩
    rw [e.apply_symm_apply]
    exact disorderedGWAddressOf_depth b n j hj q

end TFIMCKG
