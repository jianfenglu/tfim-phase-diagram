module
public import TFIMCKG.OrderedCanonicalLineLimit

/-! A sparse positive line field is an exact reweighting of the original
finite-volume pinned spin law. Both numerator and partition mass are
retained before taking any thermodynamic limits. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {E V H : Type*} [Fintype E] [Fintype V] [Fintype H]

def orderedGhostPinnedSpinAverage (s d : E → V) (J : E → ℝ) (z : V)
    (F : (V → Bool) → ℝ) : ℝ :=
  (∑ σ, if σ z then F σ * fkSpinWeight s d J σ else 0) /
  (∑ σ : V → Bool, if σ z then fkSpinWeight s d J σ else 0)

def orderedSpinFieldTilt (s d : E → V) (D : E → ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (∑ e, D e * spin (σ (s e)) * spin (σ (d e)))

theorem orderedGhostPinnedSpinPartition_pos (s d : E → V) (J : E → ℝ) (z : V) :
    0 < ∑ σ : V → Bool, if σ z then fkSpinWeight s d J σ else 0 := by
  have hw (σ : V → Bool) : 0 < fkSpinWeight s d J σ := by
    unfold fkSpinWeight
    exact Finset.prod_pos (fun _ _ => Real.exp_pos _)
  apply (hw (fun _ => true)).trans_le
  simpa using Finset.single_le_sum
    (f := fun σ : V → Bool => if σ z then fkSpinWeight s d J σ else 0)
    (fun σ _ => by split <;> first | exact (hw σ).le | exact le_rfl)
    (Finset.mem_univ (fun _ => true))

theorem orderedSpinWeight_add (s d : E → V) (J D : E → ℝ) (σ : V → Bool) :
    fkSpinWeight s d (J + D) σ =
      fkSpinWeight s d J σ * orderedSpinFieldTilt s d D σ := by
  unfold fkSpinWeight orderedSpinFieldTilt
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  rw [← Real.exp_add]
  congr 1
  simp only [Pi.add_apply,add_mul]

theorem orderedGhostPinnedSpinAverage_add (s d : E → V) (J D : E → ℝ) (z : V)
    (F : (V→Bool) → ℝ) :
    orderedGhostPinnedSpinAverage s d (J+D) z F =
      orderedGhostPinnedSpinAverage s d J z (fun σ => F σ * orderedSpinFieldTilt s d D σ) /
      orderedGhostPinnedSpinAverage s d J z (orderedSpinFieldTilt s d D) := by
  unfold orderedGhostPinnedSpinAverage
  rw [div_div_div_cancel_right₀ (orderedGhostPinnedSpinPartition_pos s d J z).ne']
  simp_rw [orderedSpinWeight_add]
  apply congrArg₂ (· / ·) <;> apply Finset.sum_congr rfl <;> intro σ _ <;>
    (split <;> ring)

theorem orderedLocalGhostMeshMean_sparseTilt (M : ℕ) (s d : E → V) (h : H → V)
    (J : E → ℝ) (B D : H → ℝ) (g : ℝ) (x : V) (i : Fin (M+1)) :
    let src := ghostTrotterSrc (n:=M) s h
    let dst := ghostTrotterDst (H:=H) (n:=M) d
    let J₀ := ghostTrotterStrength M J g B
    let shift : GhostTrotterEdge V E H M → ℝ :=
      Sum.elim (fun _ => 0) (fun p => D p.1 / ((M:ℝ)+1))
    let W := orderedSpinFieldTilt src dst shift
    let X := fun σ : GhostTrotterVertex V M → Bool => spin (σ (.inl (x,i)))
    orderedLocalGhostMeshMean M s d h J (B+D) g x i =
      orderedGhostPinnedSpinAverage src dst J₀ (.inr ()) (fun σ => X σ * W σ) /
      orderedGhostPinnedSpinAverage src dst J₀ (.inr ()) W := by
  dsimp only
  have hc : ghostTrotterStrength M J g (B+D) =
      ghostTrotterStrength M J g B +
        ((Sum.elim (fun _ => 0) (fun p => D p.1 / ((M:ℝ)+1))) : GhostTrotterEdge V E H M → ℝ) := by
    funext e
    rcases e with e|⟨j,k⟩
    · simp only [ghostTrotterStrength,Pi.add_apply,Sum.elim_inl,add_zero]
    · simp only [ghostTrotterStrength,Pi.add_apply,Sum.elim_inr,add_div]
  unfold orderedLocalGhostMeshMean
  rw [fk_ghostConnection_eq_plusMean,hc]
  exact orderedGhostPinnedSpinAverage_add _ _ _ _ _ _

end TFIMCKG
