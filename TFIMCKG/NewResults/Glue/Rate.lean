module

public import TFIMCKG.NewResults.Glue.Energy
public import TFIMCKG.NewResults.Glue.Count

/-!
# The finite FK estimate from recoverable rod modifications

Appendix J.7.3–4, pp. 132–133, L5246–5258. A successful modification
recovers the site from the output and the orientation. The open
incident spatial bridges in the output then recover the retained set.
The refresh estimate keeps these bridges open throughout. Only the
priority bit and the orientation contribute to the prefactor four.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

-- The exact open incident bridges, with their original time indices.
private theorem refreshRod_retained {R E : Type} {M : ℕ} (s d : E → R)
    (z : R) (C : Set (E × Fin (M+1))) (U : GraphFKEdge R E M → Bool)
    (hC : ∀ j ∈ C, s j.1 = z ∨ d j.1 = z) :
    C = {j | refreshRod s d z C U (.inl j) = true ∧ (s j.1 = z ∨ d j.1 = z)} := by
  ext j
  rw [Set.mem_ofPred_eq, refreshRod_inl]
  constructor
  · intro hj
    rw [ite_eq_left (hC j hj)]
    exact ⟨decide_eq_true hj, hC j hj⟩
  rintro ⟨hj,hi⟩
  rw [ite_eq_left hi] at hj
  exact of_decide_eq_true hj

/-- Given the deterministic choice and recovery properties of a rod surgery,
the failure probability is at most four times the reciprocal refresh cost
divided by the number of available sites. -/
theorem rodGlue_rate {R E : Type} [Fintype R] [Fintype E] [DecidableEq R]
    {M : ℕ} (s d : E → R) {J : E → ℝ} {K g : ℝ}
    (hJ : 0 ≤ J) (hg : 0 < g)
    (hz : ∀ z, (∑ e with s e = z ∨ d e = z, J e) ≤ 4*K)
    {m : ℕ} (hm : 1 ≤ m) (F : (GraphFKEdge R E M → Bool) → Prop)
    (V : R → Bool → (R → Bool) → (GraphFKEdge R E M → Bool) → Prop)
    (hrecover : ∀ φ U i z z', V z i φ U → V z' i φ U → z = z')
    (hcount : ∀ U, F U → ∀ φ : R → Bool, ∀ D : Finset R, D.card < m →
      ∃ z ∉ D, ∃ (C : Set (E × Fin (M+1))) (i b : Bool),
        (∀ j ∈ C, U (.inl j) = true ∧ (s j.1 = z ∨ d j.1 = z)) ∧
          V z i (Function.update φ z b) (refreshRod s d z C U)) :
    fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (fun U => if F U then 1 else 0) ≤ 4 * Real.exp (8*K+2*g) / m := by
  let L := graphFKCoupling (V := R) M J g
  let μ := fkFreeBondMarginal (graphFKSrc s) (graphFKDst d) L
  let W (z : R) (C : Set (E × Fin (M+1))) (i : Bool) (φ : R → Bool)
      (U : GraphFKEdge R E M → Bool) :=
    (∀ j ∈ C, U (.inl j) = true ∧ (s j.1 = z ∨ d j.1 = z)) ∧
      ∃ b, V z i (Function.update φ z b) (refreshRod s d z C U)
  let A (z : R) (C : Set (E × Fin (M+1))) (i : Bool) (φ : R → Bool)
      (U : GraphFKEdge R E M → Bool) :=
    V z i φ U ∧ C = {j | U (.inl j) = true ∧ (s j.1 = z ∨ d j.1 = z)}
  have hL : 0 ≤ L := graphFKCoupling_nonneg M J g hg hJ
  have hμ : ∀ U, 0 ≤ μ U := fkFreeBondMarginal_nonneg _ _ _ hL
  have hc (z C i φ) : Real.exp (-8*K-2*g) * orderedMeasuredEventMass μ (W z C i φ) ≤
      orderedMeasuredEventMass μ (fun U => ∃ b, A z C i (Function.update φ z b) U) := by
    have he := refreshRod_energy s d z C (K := K) hJ hg
    rw [Subsingleton.elim (fun a b : R => Classical.propDecidable (a = b))
      (inferInstance : DecidableEq R)] at he
    refine he ?_ (W z C i φ) (fun U => ∃ b, A z C i (Function.update φ z b) U) ?_
    · refine le_trans (le_of_eq ?_) (hz z)
      refine sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [mem_filter]
    rintro U ⟨hC,b,hv⟩
    exact ⟨fun j hj => (hC j hj).1, b, hv,
      refreshRod_retained s d z C U (fun j hj => (hC j hj).2)⟩
  have ha : ∀ φ U i z C z' C', A z C i φ U → A z' C' i φ U → z = z' ∧ C = C' := by
    intro φ U i z C z' C' h h'
    obtain rfl := hrecover φ U i z z' h.1 h'.1
    exact ⟨rfl, h.2.trans h'.2.symm⟩
  -- Take the set of all feasible sites as the forbidden set if it is too small.
  have ht := rodGlue_count μ _ m F W A hμ (Real.exp_pos _).le (by
    intro U hU φ
    apply le_of_not_gt
    intro hs
    obtain ⟨z, hz', C, i, b, hC, hv⟩ := hcount U hU φ _ hs
    apply hz'
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨C, i, hC, b, hv⟩) hc ha
  have hZ := fkFreePartition_pos (graphFKSrc s) (graphFKDst d) L hL
  rw [show -8*K-2*g = -(8*K+2*g) by ring, Real.exp_neg, mul_assoc,
    inv_mul_le_iff₀ (Real.exp_pos _)] at ht
  rw [fkFreeAverage, div_le_div_iff₀ hZ (by positivity : (0:ℝ) < m), fkFreePartition,
    Subsingleton.elim (fun a b : GraphFKEdge R E M => Classical.propDecidable (a = b))
      (inferInstance : DecidableEq (GraphFKEdge R E M))]
  simp only [mul_ite_zero, mul_one]
  rw [mul_comm _ (m : ℝ), mul_comm 4 (Real.exp _), mul_assoc]
  exact ht

end TFIMCKG
