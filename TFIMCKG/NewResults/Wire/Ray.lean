module

public import TFIMCKG.NewResults.Wire.Unique
public import TFIMCKG.NewResults.Wire.Trials

/-!
# A full rod on a prescribed arm

Appendix J.9.3, L5391–5396. Every center has a nearby observation
of a long connection. Its discrepancy from the observation at the
origin is small. Wiring disjoint boxes at the selected centers
bounds the probability of missing every hit.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Wire
open Glue
open scoped Classical

variable {w n M a b c d m : ℕ} [NeZero w] [NeZero n] {K g ε : ℝ}
  {z : CylinderVertex w n} {A : Set (CylinderVertex w n)}

/-- Keep the actual position of the full rod, within the inner disk. -/
def Meets (z : CylinderVertex w n) (A : Set (CylinderVertex w n)) (c d : ℕ)
    (U : CylinderShape w n M) :=
  ∃ x ∈ A, x ∈ centeredBox z c ∧ Hit z d x U

private theorem miss_bound {p e : ℝ} (q : Fin m → ℝ) (h : ∀ i, p ≤ q i + e)
    {t : ℝ} (ht : 0 < t) (he : 0 < e) (hm : 1 ≤ m * (t * e)) (hs : ∑ i, t * q i ≤ 1) :
    p ≤ 2 * e := by
  by_contra! h'
  have h₁ : 0 < (m : ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hm) (mul_pos ht he).le
  have h₂ : Nonempty (Fin m) := ⟨⟨0,Nat.cast_pos.mp h₁⟩⟩
  have h₃ : (∑ _ : Fin m, t * e) < ∑ i, t * q i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      mul_lt_mul_of_pos_left (by linarith only [h i,h']) ht
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₃
  exact (not_lt_of_ge hm) (h₃.trans_le hs)

theorem miss (hK : 0 < K) (hg : 0 < g) (hε : 0 < ε)
    (hA : ChartArm z A) (hw : 4*d+4 ≤ w) (hn : 4*d+4 ≤ n) (hM : 1 ≤ M)
    (hm : 1 ≤ m * (toll K g a * ε)) (hr : (m+1)*(2*a+6) ≤ b)
    (hab : a ≤ b) (hbc : 2*b ≤ c) (hcd : c ≤ d) {T : ℕ} (hT : 2*d+1 ≤ T)
    (hp : law (M := M) K g (event z 1 c d) ≤ law (M := M) K g (event z 1 a T) + ε) :
    law (M := M) K g (fun U => event z 1 c d U ∧ ¬ Meets z A c d U) ≤ 2*ε := by
  obtain ⟨x,hx,hdis⟩ := exists_chartArm_centers hA a m (by omega) (by omega)
  have hy (i) := centeredBox_mono z hr (hx i).2
  have hsub (i) : window M (x i) a ⊆ window M z d := window_shift (hy i) (by omega)
  have hs := sum_trials hK hg (by omega) (by omega) hM x
    (fun _ _ hij => Disjoint.preimage Prod.fst (hdis hij)) hsub
  refine miss_bound _ ?_ (toll_pos hK g a) hε hm hs
  intro i
  have h₁ := compare_large hK hg (b := T) (hy i) (by omega) (by omega) le_rfl hp
  refine le_trans (law_union hK hg ?_) (add_le_add le_rfl h₁)
  rintro U ⟨hu,hno⟩
  by_cases h : event (x i) 1 a T U
  · obtain ⟨v,hv,_⟩ := h
    refine Or.inl ⟨fun j hh => hno ⟨x j,(hx j).1,centeredBox_mono z (by omega) (hy j),hh⟩,
      v 0,(hv 0).1,?_⟩
    exact (hv 0).2.mono (window_shift_back (hy i) (by omega))
  exact Or.inr ⟨hu,h⟩

end TFIMCKG.Wire
