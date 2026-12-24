module

public import TFIMCKG.NewResults.Slab.Match
public import TFIMCKG.OrderedTrotterKernel
import TFIMCKG.CriticalTemporalColumn
import TFIMCKG.ScalarKMS

/-!
# Temporal paths of one replica color

Finite periodic-time comparison for Appendix L.1.2, p. 154, L5715–L5723.
On a monochromatic segment the orientation couplings dominate the ordinary
temporal couplings. Opening every internal step costs at most the full
column factor, including when the segment crosses time zero.
-/

public section
namespace TFIMCKG

variable {L M : ℕ} {b : Boundary} {g : ℝ} {J : FKTrotterEdge L M b → ℝ}

private theorem fkTemporalSteps_open_ge (i : Site L) (hg : 0 < g) (hJ : ∀ e, 0 ≤ J e)
    (D : Finset (Fin (M+1)))
    (hD : ∀ t ∈ D, J (.inr (i,t)) = fkTrotterCoupling (b := b) 0 g (.inr (i,t))) :
    Real.exp (-2*g) ≤ fkFreeAverage fkTrotterSrc fkTrotterDst J
      (fkAllOpenIndicator (D.map (columnEdgeEmbedding b i))) := by
  refine le_trans ?_ (fkFreeAverage_all_open_ge_indicator _ _ J hJ _)
  rw [Finset.prod_map]
  let δ := g / ((M+1 : ℕ) : ℝ)
  have hδ : 0 < δ := div_pos hg (by positivity)
  have hcard : D.card ≤ M+1 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ D
  calc
    Real.exp (-2*g) = Real.exp (-2*δ) ^ (M+1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      unfold δ
      field_simp
    _ ≤ Real.exp (-2*δ) ^ D.card :=
      pow_le_pow_of_le_one (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hδ.le)) hcard
    _ = ∏ _t ∈ D, Real.exp (-2*δ) := (Finset.prod_const _).symm
    _ = _ := by
      refine Finset.prod_congr rfl fun t ht => ?_
      have he : Real.exp (-2 * J (columnEdgeEmbedding b i t)) = Real.tanh δ :=
        (congrArg (fun z => Real.exp (-2*z)) (hD t ht)).trans
          (fkTrotterTemporalClosure hg (i,t))
      rw [eq_div_iff (by positivity), he]
      exact exp_neg_two_mul_one_add_tanh δ

/-- The orientation correlation between two times in a connected set of one
color is at least `exp (-2*g)`. Connectivity is tested against all
equivalence relations containing the internal successor steps. -/
theorem exp_neg_two_mul_le_replicaPair_of_time_path (i : Site L) (hg : 0 < g)
    (hJ : ∀ e, 0 ≤ J e)
    (ht : ∀ t, trotterTemporalIsing (g / ((M+1 : ℕ) : ℝ)) ≤ J (.inr (i,t)))
    (c : SpinConfig (FKTrotterVertex L M)) (h : Bool) (A : Finset (Fin (M+1)))
    (hc : ∀ t ∈ A, c (i,t) = h)
    (hA : ∀ R : Fin (M+1) → Fin (M+1) → Prop, Equivalence R →
      (∀ t, t ∈ A → t+1 ∈ A → R t (t+1)) → ∀ x ∈ A, ∀ y ∈ A, R x y) :
    ∀ x ∈ A, ∀ y ∈ A, Real.exp (-2*g) ≤
      replicaPair fkTrotterSrc fkTrotterDst J c h (i,x) (i,y) := by
  intro x hx y hy
  rw [replicaPair, ite_eq_left ⟨hc x hx, hc y hy⟩]
  let D := A.filter fun t => t+1 ∈ A
  let P (e : FKTrotterEdge L M b) :=
    min (fkTrotterCoupling 0 g e) (replicaCoupling fkTrotterSrc fkTrotterDst J c e)
  have hP (e) : 0 ≤ P e :=
    le_min (fkTrotterCoupling_nonneg le_rfl hg e)
      (replicaCoupling_nonneg _ _ hJ c e)
  have hD (t) (hmem : t ∈ D) :
      P (.inr (i,t)) = fkTrotterCoupling (b := b) 0 g (.inr (i,t)) := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hmem
    apply min_eq_left
    rw [replicaCoupling, fkTrotterSrc, fkTrotterDst,
      ite_eq_left ((hc t h₁).trans (hc (t+1) h₂).symm), two_mul]
    exact (ht t).trans (le_add_of_nonneg_right (hJ _))
  refine le_trans ?_ (disorderedIsingZeroTwoPoint_mono _ _ hP (fun _ => min_le_right _ _) _ _)
  rw [disorderedZeroTwoPoint_eq_FK]
  refine (fkTemporalSteps_open_ge i hg hP D hD).trans ?_
  unfold fkConnectionProb fkFreeAverage
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left ?_ (fkFreeBondMarginal_nonneg _ _ P hP ω))
    (fkFreePartition_pos _ _ P hP).le
  dsimp only [fkAllOpenIndicator]
  split
  · rename_i hω
    have hconn : fkIntrinsicConnected fkTrotterSrc fkTrotterDst ω (i,x) (i,y) := by
      refine hA _ ((fkClusterSetoid fkTrotterSrc fkTrotterDst ω).iseqv.comap
        (fun t => (i,t))) ?_ x hx y hy
      intro t ht₁ ht₂
      exact Relation.EqvGen.rel _ _ ⟨columnEdgeEmbedding b i t,
        hω _ (Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨ht₁, ht₂⟩, rfl⟩), rfl, rfl⟩
    rw [ite_eq_left hconn]
  · split <;> norm_num

/-- For a constant color on the full periodic column, the bound holds at all times. -/
theorem exp_neg_two_mul_le_replicaPair_of_const_column (i : Site L) (hg : 0 < g)
    (hJ : ∀ e, 0 ≤ J e)
    (ht : ∀ t, trotterTemporalIsing (g / ((M+1 : ℕ) : ℝ)) ≤ J (.inr (i,t)))
    (c : SpinConfig (FKTrotterVertex L M)) (h : Bool)
    (hc : ∀ t, c (i,t) = h) (x y : Fin (M+1)) :
    Real.exp (-2*g) ≤ replicaPair fkTrotterSrc fkTrotterDst J c h (i,x) (i,y) := by
  refine exp_neg_two_mul_le_replicaPair_of_time_path i hg hJ ht c h Finset.univ
    (fun t _ => hc t) ?_ x (Finset.mem_univ _) y (Finset.mem_univ _)
  intro R hR hstep a _ d _
  have hzero (t) : R 0 t := by
    induction t using Fin.induction with
    | zero => exact hR.refl _
    | succ t ih =>
      rw [← Fin.coeSucc_eq_succ]
      exact hR.trans ih (hstep _ (Finset.mem_univ _) (Finset.mem_univ _))
  exact hR.trans (hR.symm (hzero a)) (hzero d)

end TFIMCKG
