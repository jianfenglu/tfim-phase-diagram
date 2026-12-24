module

public import TFIMCKG.NewResults.Mask.Split
import TFIMCKG.OrderedFKCoarseOccupancyMeshBound
import TFIMCKG.DisorderedBGDomain

/-!
# A remote cut bounds the signed partition deficit

Appendix I.3.3, pp. 111–112, L4634. The second part of a split cut
provides a remote target. Charge one open edge on each part, then bound
connectivity in the remaining graph by the ordinary Ising two-point
function. This argument uses no geometric assumptions on the finite graph.
-/

public section
namespace TFIMCKG
open scoped Classical

section
variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V) {J : E → ℝ}

/-- The connection can be tested without inspecting either marked edge.
Sequential finite energy pays at most twice the coupling per edge. -/
private theorem orderedFKEventMass_pair_open_le (hJ : 0 ≤ J) (P : (E → Bool) → Prop)
    (e f : E) (hne : e ≠ f) (he : orderedFKDoesNotRead P e) (hf : orderedFKDoesNotRead P f) :
    orderedFKEventMass s d J (fun ω => (P ω ∧ ω e = true) ∧ ω f = true) ≤
      4 * J e * J f * orderedFKEventMass s d J P := by
  have bound (A : (E → Bool) → Prop) (i : E) (hi : orderedFKDoesNotRead A i) :
      orderedFKEventMass s d J (fun ω => A ω ∧ ω i = true) ≤
        2 * J i * orderedFKEventMass s d J A := by
    refine (orderedFKEventMass_mark_le s d J hJ A i hi true).trans
      (mul_le_mul_of_nonneg_right ?_ (orderedFKEventMass_nonneg s d J hJ A))
    rw [orderedFKPrescribedMarkUpper, ite_eq_left rfl, neg_mul, sub_le_comm]
    exact Real.one_sub_le_exp_neg _
  have hf' : orderedFKDoesNotRead (fun ω => P ω ∧ ω e = true) f := by
    refine orderedFKDoesNotRead_and f hf ?_
    intro ω bit
    simp only [Function.update_of_ne hne]
  refine (bound _ f hf').trans ?_
  calc
    _ ≤ 2 * J f * (2 * J e * orderedFKEventMass s d J P) :=
      mul_le_mul_of_nonneg_left (bound P e he) (mul_nonneg zero_le_two (hJ f))
    _ = _ := by ring

/-- Upper bound for a single pair of edges and a single pair of endpoints.
Restoring the cut can only enlarge the connection event. -/
private theorem cut_connection_pair_le [DecidableEq V] (hJ : 0 ≤ J)
    (p q : E → Bool) (e f : E) (hne : e ≠ f) (hp : p e = true) (hq : q f = true)
    (x y : V) {c : ℝ} (hxy : disorderedIsingZeroTwoPoint s d J x y ≤ c) :
    orderedFKEventMass s d J (fun ω =>
      (fkIntrinsicConnected s d (fun i => if p i || q i then false else ω i) x y ∧
        ω e = true) ∧ ω f = true) / fkFreePartition s d J ≤ 4 * J e * J f * c := by
  let P (ω : E → Bool) := fkIntrinsicConnected s d
    (fun i => if p i || q i then false else ω i) x y
  have hread (i : E) (hi : (p i || q i) = true) : orderedFKDoesNotRead P i := by
    intro ω bit
    have hmask : (fun j => if p j || q j then false else Function.update ω i bit j) =
        (fun j => if p j || q j then false else ω j) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [hi, ite_true]
      · rw [Function.update_of_ne hj]
    simp only [P, hmask]
  have hZ := fkFreePartition_pos s d J hJ
  have hP : orderedFKEventMass s d J P / fkFreePartition s d J ≤ c := by
    rw [disorderedZeroTwoPoint_eq_FK, fkConnectionProb, orderedFKFreeAverage_indicator_eq_mass] at hxy
    refine le_trans (div_le_div_of_nonneg_right (orderedFKEventMass_mono s d J hJ ?_) hZ.le) hxy
    intro ω h
    refine fkIntrinsicConnected_mono ?_ h
    intro i
    show (if p i || q i then false else ω i) ≤ ω i
    split
    · exact Bool.false_le _
    · exact le_rfl
  have hm := orderedFKEventMass_pair_open_le s d hJ P e f hne
    (hread e (by simp [hp])) (hread f (by simp [hq]))
  refine (div_le_div_of_nonneg_right hm hZ.le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hP
    (mul_nonneg (mul_nonneg (by norm_num) (hJ e)) (hJ f))

private theorem one_sub_exp_fieldLogZ_twist_eq [DecidableEq V] (hJ : 0 ≤ J) (p : E → Bool) :
    1 - Real.exp (fieldLogZ s d (sheetSign p * J) 0 - fieldLogZ s d J 0) =
      orderedFKEventMass s d J (fun ω => ¬ ∃ x, fkTwistCompatible s d p ω x) /
        fkFreePartition s d J := by
  rw [exp_fieldLogZ_twist_sub_eq_fkFreeAverage, fkFreeAverage,
    one_sub_div (fkFreePartition_pos s d J hJ).ne']
  apply congrArg (· / fkFreePartition s d J)
  rw [fkFreePartition, ← Finset.sum_sub_distrib, orderedFKEventMass]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ∃ x, fkTwistCompatible s d p ω x <;> simp [h]

end

/-- Two disjoint parts of a cut are charged by their total coupling and
an upper bound on all ordinary two-point functions between them. -/
theorem fieldLogZ_twist_remote_le {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (s d : E → V) {J : E → ℝ} {c : ℝ}
    (hJ : 0 ≤ J) (p q : E → Bool) (disj : ∀ e, p e = true → q e = false)
    (a : V → Bool) (cut : ∀ e, (a (s e) ^^ a (d e)) = (p e ^^ q e))
    (hc : 0 ≤ c)
    (decay : ∀ e, p e = true → ∀ f, q f = true → ∀ x, (x = s e ∨ x = d e) →
      ∀ y, (y = s f ∨ y = d f) → disorderedIsingZeroTwoPoint s d J x y ≤ c) :
    1 - Real.exp (fieldLogZ s d (sheetSign p * J) 0 - fieldLogZ s d J 0) ≤
      16 * (∑ e, if p e then J e else 0) * (∑ f, if q f then J f else 0) * c := by
  let S := Finset.univ.filter fun e => p e = true
  let T := Finset.univ.filter fun f => q f = true
  let b (e : E) := if a (s e) then s e else d e
  have hb (e : E) : b e = s e ∨ b e = d e := by
    unfold b
    split
    · exact .inl rfl
    · exact .inr rfl
  let A (ef : E × E) (ω : E → Bool) :=
    (fkIntrinsicConnected s d (fun i => if p i || q i then false else ω i) (b ef.1) (b ef.2) ∧
      ω ef.1 = true) ∧ ω ef.2 = true
  have hsum : orderedFKEventMass s d J (fun ω => ¬ ∃ x, fkTwistCompatible s d p ω x) ≤
      ∑ ef ∈ S ×ˢ T, orderedFKEventMass s d J (A ef) := by
    have h := orderedFKEventMass_exists_le_sum s d J hJ (S ×ˢ T) (fun _ => True) A
    simp only [true_and] at h
    refine le_trans (orderedFKEventMass_mono s d J hJ ?_) h
    intro ω hω
    obtain ⟨e, hp, f, hq, hconn⟩ :=
      exists_fkIntrinsicConnected_of_not_fkTwistCompatible s d p q disj a cut ω hω
    exact ⟨(e, f), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩, hconn⟩
  rw [one_sub_exp_fieldLogZ_twist_eq s d hJ]
  refine (div_le_div_of_nonneg_right hsum (fkFreePartition_pos s d J hJ).le).trans ?_
  rw [Finset.sum_div, Finset.sum_product, ← Finset.sum_filter, ← Finset.sum_filter]
  calc
    _ ≤ ∑ e ∈ S, ∑ f ∈ T, 4 * J e * J f * c := by
      refine Finset.sum_le_sum fun e he => Finset.sum_le_sum fun f hf => ?_
      have hp := (Finset.mem_filter.mp he).2
      have hq := (Finset.mem_filter.mp hf).2
      have hne : e ≠ f := by
        intro h
        subst f
        exact Bool.false_ne_true ((disj e hp).symm.trans hq)
      exact cut_connection_pair_le s d hJ p q e f hne hp hq (b e) (b f)
        (decay e hp f hq _ (hb e) _ (hb f))
    _ = 4 * (∑ e ∈ S, J e) * (∑ f ∈ T, J f) * c := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 16) ?_) ?_) hc
      · exact Finset.sum_nonneg fun e _ => hJ e
      · exact Finset.sum_nonneg fun f _ => hJ f

end TFIMCKG
