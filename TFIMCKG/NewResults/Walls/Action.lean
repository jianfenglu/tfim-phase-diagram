module

public import TFIMCKG.NewResults.Walls.Mean
public import TFIMCKG.NewResults.Walls.Cross

/-!
# The neutral overlap as an action on full configurations

Charge one half of an internal edge to each endpoint and all of a
boundary edge to the inside endpoint. There is no external interaction
between fixed spins in this action. In particular inactive spins
contribute the same normalization for either face orientation.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- Contribution at `i` in the direction of `j`, before the edge strength. -/
def wallEntry (D : Finset V) (p : V → ℝ) (z : SpinConfig V) (i j : V) : ℝ :=
  if i ∈ D then spin (z i) * (if j ∈ D then spin (z j) / 2 else p j) else 0

def wallAction (src dst : E → V) (J : E → ℝ) (D : Finset V) (p : V → ℝ)
    (z : SpinConfig V) :=
  ∑ e, J e * (wallEntry D p z (src e) (dst e) + wallEntry D p z (dst e) (src e))

section Energy
variable (src dst : E → V) (J : E → ℝ) (D : Finset V) (p : V → ℝ) (z : SpinConfig V)

omit [Fintype V] in
private theorem wallEntry_split (i j : V) (u : ℝ) :
    u * (wallEntry D p z i j + wallEntry D p z j i) =
      (if i ∈ D ∧ j ∈ D then u * spin (z i) * spin (z j) else 0) +
      ∑ x : D, (if i = x.val ∧ j ∉ D then u * p j
        else if j = x.val ∧ i ∉ D then u * p i else 0) * spin (z x.val) := by
  have hf (x : D) : i ∉ D → i ≠ x.val := fun h he => h (he ▸ x.property)
  have hg (x : D) : j ∉ D → j ≠ x.val := fun h he => h (he ▸ x.property)
  by_cases hi : i ∈ D <;> by_cases hj : j ∈ D
  · simp [wallEntry,hi,hj]
    ring
  · have he (x : D) : i = x.val ↔ (⟨i,hi⟩ : D) = x := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [wallEntry,hi,hj,he,ite_mul]
    ring
  · have he (x : D) : j = x.val ↔ (⟨j,hj⟩ : D) = x := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [wallEntry,hi,hj,he,ite_mul]
    ring
  · simp [wallEntry,hi,hj,fun x => hf x hi,fun x => hg x hj]

omit [Fintype V] in
private theorem wallAction_weight :
    Real.exp (wallAction src dst J D p z) =
      disorderedIsingWeight (disorderedFreeSrc D src dst) (disorderedFreeDst D src dst)
        (fun e => J e.val) (wallFlux src dst J D p) (fun i => z i.val) := by
  simp only [wallAction,wallEntry_split, Finset.sum_add_distrib,disorderedIsingWeight,
    fkSpinWeight,← Real.exp_sum,Real.exp_add]
  congr 2
  · rw [← Finset.sum_filter,Finset.sum_subtype _ (p := fun e => src e ∈ D ∧ dst e ∈ D)
      (fun e => by simp)]
    rfl
  · rw [Finset.sum_comm]
    simp only [wallFlux, Finset.sum_mul]

end Energy

theorem logMeanExp_wallAction (src dst : E → V) (J : E → ℝ) (D : Finset V)
    (p : V → ℝ) :
    logMeanExp (wallAction src dst J D p) =
      fieldLogZ (disorderedFreeSrc D src dst) (disorderedFreeDst D src dst)
        (fun e => J e.val) (wallFlux src dst J D p) -
        Real.log (Fintype.card (SpinConfig D) : ℝ) := by
  let f := disorderedIsingWeight (disorderedFreeSrc D src dst) (disorderedFreeDst D src dst)
    (fun e => J e.val) (wallFlux src dst J D p)
  let e : D ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let F (x : SpinConfig D) := Real.log (f x)
  have h : wallAction src dst J D p = fun z : SpinConfig V => F (z ∘ e) := by
    funext z
    exact (Real.log_exp _).symm.trans (congrArg Real.log (wallAction_weight src dst J D p z))
  rw [h,logMeanExp_restrict e F,logMeanExp,fieldLogZ]
  simp only [F,f, Real.exp_log (disorderedIsingWeight_pos _ _ _ _ _)]

/-- The common normalizing constant cancels in the neutral log ratio. -/
theorem overlapWallCost_eq_action (src dst : E → V) (J : E → ℝ) (D U W : Finset V) :
    overlapWallCost src dst J D U W =
      logMeanExp (wallAction src dst J D (U.piecewise 1 0 + W.piecewise 1 0)) -
      logMeanExp (wallAction src dst J D (U.piecewise 1 0 + -W.piecewise 1 0)) := by
  rw [logMeanExp_wallAction,logMeanExp_wallAction,wallFlux_add,wallFlux_add,wallFlux_neg,
    sub_sub_sub_cancel_right]
  rfl

end TFIMCKG
