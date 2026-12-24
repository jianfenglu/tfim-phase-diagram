module

public import TFIMCKG.NewResults.Currents.Incidence

/-!
# Labeled allocations in a two-sheet cover

Appendix I.2.1, p. 108, L4542–L4546. Each occurrence has a tail sheet
`x e` and a head sheet `x e + s e`. The lifted incidence counts both ends
separately, including when the base edge is a loop. Components are taken in
the base support, including its isolated vertices.
-/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Classical

variable {V E W : Type*} [Fintype E]

/-- Grouping by a composite map is the same as grouping twice. -/
theorem binaryFiberSum_comp [Fintype V] (p : E → V) (q : V → W) (x : E → ZMod 2) :
    binaryFiberSum (q ∘ p) x = binaryFiberSum q (binaryFiberSum p x) := by
  have h : binaryFiberSum (q ∘ p) = (binaryFiberSum q).comp (binaryFiberSum p) := by
    apply LinearMap.pi_ext
    intro e a
    rw [LinearMap.comp_apply, binaryFiberSum_single, binaryFiberSum_single,
      binaryFiberSum_single, Function.comp_apply]
  exact DFunLike.congr_fun h x

/-- The indicator of sheet `i` in characteristic two is `1 + i + x e`. -/
theorem binaryFiberSum_sheet (p : E → V) (x : E → ZMod 2) (v : V) (i : ZMod 2) :
    binaryFiberSum (fun e => (p e, x e)) 1 (v, i) =
      binaryFiberSum p ((1 + i) • 1 + x) v := by
  have hind : ∀ a b : ZMod 2, (if a = b then (1 : ZMod 2) else 0) = (1 + b) + a := by
    decide
  simp only [binaryFiberSum_apply, Finset.sum_filter, Prod.mk.injEq, Pi.one_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : p e = v
  · simpa only [h, true_and, ite_true] using hind (x e) i
  · simp only [h, false_and, ite_false]

variable (src dst : E → V) (s x : E → ZMod 2)

/-- Degree parity at each lifted vertex, for the specified tail sheets and seam. -/
def twoSheetBoundary : V × ZMod 2 → ZMod 2 :=
  binaryIncidence (fun e => (src e, x e)) (fun e => (dst e, x e + s e)) 1

/-- The two parity equations differ by exactly the total incident degree. -/
theorem twoSheetBoundary_apply (v : V) (i : ZMod 2) :
    twoSheetBoundary src dst s x (v, i) =
      (1 + i) * binaryIncidence src dst 1 v +
        (binaryIncidence src dst x v + binaryFiberSum dst s v) := by
  change binaryFiberSum (fun e => (src e, x e)) 1 (v, i) +
    binaryFiberSum (fun e => (dst e, (x + s) e)) 1 (v, i) = _
  rw [binaryFiberSum_sheet, binaryFiberSum_sheet, ← add_assoc, map_add (binaryFiberSum dst),
    Pi.add_apply, ← add_assoc, ← Pi.add_apply, ← LinearMap.add_apply, ← binaryIncidence]
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc]

/-- Both sheets are sourceless exactly for even total degree and the affine
incidence equation whose charge places each seam bit at its head. -/
theorem twoSheetBoundary_eq_zero_iff :
    twoSheetBoundary src dst s x = 0 ↔
      binaryIncidence src dst 1 = 0 ∧ binaryIncidence src dst x = binaryFiberSum dst s := by
  constructor
  · intro h
    have h₁ : binaryIncidence src dst x + binaryFiberSum dst s = 0 := by
      funext v
      simpa only [twoSheetBoundary_apply, ZModModule.add_self, zero_mul, zero_add,
        Pi.add_apply, Pi.zero_apply] using congrFun h (v, 1)
    refine ⟨?_, by rwa [add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self] at h₁⟩
    funext v
    have hv := congrFun h₁ v
    rw [Pi.add_apply] at hv
    simpa only [twoSheetBoundary_apply, add_zero, one_mul, hv, Pi.zero_apply] using
      congrFun h (v, 0)
  · rintro ⟨hdeg, h⟩
    funext ⟨v, i⟩
    rw [twoSheetBoundary_apply, hdeg, Pi.zero_apply, mul_zero, h, ZModModule.add_self,
      zero_add, Pi.zero_apply]

/-- Under total evenness the equation on either sheet alone is sufficient.
In particular checking sheet zero forces the equation on sheet one. -/
theorem twoSheetBoundary_eq_zero_iff_sheet (hdeg : binaryIncidence src dst 1 = 0)
    (i : ZMod 2) :
    twoSheetBoundary src dst s x = 0 ↔ ∀ v, twoSheetBoundary src dst s x (v, i) = 0 := by
  rw [twoSheetBoundary_eq_zero_iff, and_iff_right hdeg, funext_iff]
  simp only [twoSheetBoundary_apply, hdeg, Pi.zero_apply, mul_zero, zero_add,
    add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]

variable [Fintype V]

/-- Summing the shifted charge over a component counts every seam bit there once. -/
theorem sum_binaryFiberSum_component (c : Quotient (fkClusterSetoid src dst (fun _ => true))) :
    (∑ v with (Quotient.mk (fkClusterSetoid src dst (fun _ => true))) v = c, binaryFiberSum dst s v) =
      ∑ e with (Quotient.mk (fkClusterSetoid src dst (fun _ => true))) (dst e) = c, s e := by
  rw [← binaryFiberSum_apply, ← binaryFiberSum_comp, binaryFiberSum_apply]
  rfl

/-- Solvability on the cover, with the seam test written directly on occurrences. -/
theorem exists_twoSheetBoundary_eq_zero_iff :
    (∃ x, twoSheetBoundary src dst s x = 0) ↔
      binaryIncidence src dst 1 = 0 ∧
        ∀ c : Quotient (fkClusterSetoid src dst (fun _ => true)), (∑ e with (Quotient.mk (fkClusterSetoid src dst (fun _ => true))) (dst e) = c, s e) = 0 := by
  simp only [twoSheetBoundary_eq_zero_iff, exists_and_left, exists_binaryIncidence_eq_iff,
    sum_binaryFiberSum_component]

/-- Labeled cover allocations have the full homogeneous count when all component
seam sums vanish and the base has even degrees. Otherwise the count is zero. -/
theorem card_twoSheetBoundary_zero :
    Fintype.card {x // twoSheetBoundary src dst s x = 0} =
      if binaryIncidence src dst 1 = 0 ∧
          ∀ c : Quotient (fkClusterSetoid src dst (fun _ => true)), (∑ e with (Quotient.mk (fkClusterSetoid src dst (fun _ => true))) (dst e) = c, s e) = 0 then
        2 ^ (Fintype.card E + Fintype.card (Quotient (fkClusterSetoid src dst (fun _ => true))) - Fintype.card V)
      else 0 := by
  by_cases h : binaryIncidence src dst 1 = 0
  · have he : ∀ x, twoSheetBoundary src dst s x = 0 ↔
        binaryIncidence src dst x = binaryFiberSum dst s := by
      intro x
      rw [twoSheetBoundary_eq_zero_iff, and_iff_right h]
    rw [Fintype.card_congr (Equiv.subtypeEquivRight he), card_binaryIncidence_fiber]
    simp only [sum_binaryFiberSum_component, h, true_and]
  · rw [ite_eq_right (fun hh => h hh.1)]
    exact Fintype.card_eq_zero_iff.mpr
      ⟨fun x => h ((twoSheetBoundary_eq_zero_iff src dst s x.val).mp x.property).1⟩

/-- Ordinary replicas impose precisely the homogeneous count for even degrees. -/
theorem card_twoSheetBoundary_zero_seam (h : binaryIncidence src dst 1 = 0) :
    Fintype.card {x // twoSheetBoundary src dst 0 x = 0} =
      Fintype.card (binaryIncidence src dst).ker := by
  rw [card_twoSheetBoundary_zero, card_ker_binaryIncidence]
  exact ite_eq_left ⟨h, fun _ => Finset.sum_const_zero⟩

/-- At fixed even total degrees the cover count equals the ordinary count
multiplied by the indicator of the component test. -/
theorem card_twoSheetBoundary_eq_ite (h : binaryIncidence src dst 1 = 0) :
    Fintype.card {x // twoSheetBoundary src dst s x = 0} =
      if ∀ c : Quotient (fkClusterSetoid src dst (fun _ => true)), (∑ e with (Quotient.mk (fkClusterSetoid src dst (fun _ => true))) (dst e) = c, s e) = 0 then
        Fintype.card {x // twoSheetBoundary src dst 0 x = 0}
      else 0 := by
  rw [card_twoSheetBoundary_zero_seam src dst h, card_ker_binaryIncidence,
    card_twoSheetBoundary_zero]
  simp only [h, true_and]

section Multiplicities

variable (N : E → ℕ)

/-- A separate label for each copy of each edge of multiplicity `N e`. -/
abbrev CurrentOccurrence := Σ e : E, Fin (N e)

/-- Total number of labeled occurrences. -/
theorem card_currentOccurrence :
    Fintype.card (CurrentOccurrence N) = ∑ e, N e := by
  simp only [CurrentOccurrence, Fintype.card_sigma, Fintype.card_fin]

omit [Fintype V] [Fintype E] in
/-- Forgetting labels preserves precisely the positive-multiplicity support,
even at a vertex incident only to edges of multiplicity zero. -/
theorem fkClusterSetoid_currentOccurrence :
    fkClusterSetoid (src ∘ ((Sigma.fst : CurrentOccurrence N → E))) (dst ∘ ((Sigma.fst : CurrentOccurrence N → E))) (fun _ => true) = (fkClusterSetoid src dst (fun e => decide (0 < N e))) := by
  have h : (fun v w => ∃ i : CurrentOccurrence N, true = true ∧
              (src ∘ ((Sigma.fst : CurrentOccurrence N → E))) i = v ∧ (dst ∘ ((Sigma.fst : CurrentOccurrence N → E))) i = w) =
           (fun v w => ∃ e, decide (0 < N e) = true ∧ src e = v ∧ dst e = w) := by
    funext v w
    apply propext
    constructor
    · rintro ⟨⟨e, i⟩, _, hv, hw⟩
      exact ⟨e, decide_eq_true i.pos, hv, hw⟩
    · rintro ⟨e, he, hv, hw⟩
      exact ⟨⟨e, ⟨0, of_decide_eq_true he⟩⟩, rfl, hv, hw⟩
  apply Setoid.ext
  intro v w
  change fkIntrinsicConnected _ _ _ v w ↔ fkIntrinsicConnected _ _ _ v w
  unfold fkIntrinsicConnected
  rw [h]

/-- A seam sum over labels counts each base-edge bit with its multiplicity. -/
theorem sum_currentOccurrence (P : E → Prop) [DecidablePred P] :
    (∑ i : CurrentOccurrence N with P i.1, s i.1) =
      ∑ e with P e, (N e : ZMod 2) * s e := by
  simp only [CurrentOccurrence, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero]

/-- Projecting repeated labels along a base-edge map. -/
theorem binaryFiberSum_currentOccurrence (p : E → W) :
    binaryFiberSum (p ∘ ((Sigma.fst : CurrentOccurrence N → E))) (s ∘ ((Sigma.fst : CurrentOccurrence N → E))) =
      binaryFiberSum p (fun e => (N e : ZMod 2) * s e) := by
  funext w
  rw [binaryFiberSum_apply, binaryFiberSum_apply]
  exact sum_currentOccurrence s N (fun e => p e = w)

omit [Fintype V] in
/-- All occurrences together have the base incident degree of `N` modulo two. -/
theorem binaryIncidence_currentOccurrence_one :
    binaryIncidence (src ∘ ((Sigma.fst : CurrentOccurrence N → E))) (dst ∘ ((Sigma.fst : CurrentOccurrence N → E))) 1 =
      binaryIncidence src dst (fun e => (N e : ZMod 2)) := by
  change binaryIncidence _ _ ((1 : E → ZMod 2) ∘ ((Sigma.fst : CurrentOccurrence N → E))) = _
  rw [binaryIncidence, LinearMap.add_apply, binaryFiberSum_currentOccurrence,
    binaryFiberSum_currentOccurrence]
  simp only [Pi.one_apply, mul_one]
  rfl

/-- Sheet indicators grouped by base edge give the parity of its assigned copies. -/
theorem binaryFiberSum_currentOccurrence_fst (a : CurrentOccurrence N → ZMod 2) (e : E) :
    binaryFiberSum ((Sigma.fst : CurrentOccurrence N → E)) a e = ∑ j : Fin (N e), a ⟨e, j⟩ := by
  rw [binaryFiberSum_apply, Finset.sum_filter, Fintype.sum_sigma,
    Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · simp only [ite_true]
  · intro f _ hfe
    simp only [hfe, ite_false, Finset.sum_const_zero]

omit [Fintype V] in
/-- The affine equation after grouping tail-sheet assignments by base edge. -/
theorem twoSheetBoundary_currentOccurrence_eq_zero_iff (a : CurrentOccurrence N → ZMod 2) :
    twoSheetBoundary (src ∘ ((Sigma.fst : CurrentOccurrence N → E))) (dst ∘ ((Sigma.fst : CurrentOccurrence N → E))) (s ∘ ((Sigma.fst : CurrentOccurrence N → E))) a = 0 ↔
      binaryIncidence src dst (fun e => (N e : ZMod 2)) = 0 ∧
        binaryIncidence src dst (fun e => ∑ j : Fin (N e), a ⟨e, j⟩) =
          binaryFiberSum dst (fun e => (N e : ZMod 2) * s e) := by
  have ha : binaryFiberSum ((Sigma.fst : CurrentOccurrence N → E)) a = (fun e => ∑ j : Fin (N e), a ⟨e, j⟩) :=
    funext (binaryFiberSum_currentOccurrence_fst N a)
  rw [twoSheetBoundary_eq_zero_iff, binaryIncidence_currentOccurrence_one,
    binaryFiberSum_currentOccurrence, ← ha]
  simp only [binaryIncidence, LinearMap.add_apply, binaryFiberSum_comp]

omit [Fintype V] in
/-- Aggregate charge in the support of the repeated edge family. -/
theorem sum_currentOccurrence_component (c : Quotient (fkClusterSetoid src dst (fun e => decide (0 < N e)))) :
    (∑ i : CurrentOccurrence N with Quotient.mk (fkClusterSetoid src dst (fun e => decide (0 < N e))) (dst i.1) = c, s i.1) =
      ∑ e with Quotient.mk (fkClusterSetoid src dst (fun e => decide (0 < N e))) (dst e) = c, (N e : ZMod 2) * s e :=
  sum_currentOccurrence s N (fun e => Quotient.mk (fkClusterSetoid src dst (fun e => decide (0 < N e))) (dst e) = c)

/-- Existence for the expansion of a fixed total integer current. -/
theorem exists_twoSheetBoundary_currentOccurrence_eq_zero_iff :
    (∃ x, twoSheetBoundary (src ∘ ((Sigma.fst : CurrentOccurrence N → E))) (dst ∘ ((Sigma.fst : CurrentOccurrence N → E))) (s ∘ ((Sigma.fst : CurrentOccurrence N → E))) x = 0) ↔
      binaryIncidence src dst (fun e => (N e : ZMod 2)) = 0 ∧
        ∀ c : Quotient (fkClusterSetoid src dst (fun e => decide (0 < N e))),
          (∑ e with Quotient.mk (fkClusterSetoid src dst (fun e => decide (0 < N e))) (dst e) = c, (N e : ZMod 2) * s e) = 0 := by
  rw [exists_twoSheetBoundary_eq_zero_iff, binaryIncidence_currentOccurrence_one,
    fkClusterSetoid_currentOccurrence]
  simp only [Function.comp_apply, sum_currentOccurrence_component]

/-- L4546 with actual edge multiplicities. The component count concerns the
positive support and the seam sum concerns multiplicities modulo two. -/
theorem card_twoSheetBoundary_currentOccurrence_zero :
    Fintype.card {x // twoSheetBoundary (src ∘ ((Sigma.fst : CurrentOccurrence N → E))) (dst ∘ ((Sigma.fst : CurrentOccurrence N → E))) (s ∘ ((Sigma.fst : CurrentOccurrence N → E))) x = 0} =
      if binaryIncidence src dst (fun e => (N e : ZMod 2)) = 0 ∧
          ∀ c : Quotient (fkClusterSetoid src dst (fun e => decide (0 < N e))),
            (∑ e with Quotient.mk (fkClusterSetoid src dst (fun e => decide (0 < N e))) (dst e) = c, (N e : ZMod 2) * s e) = 0 then
        2 ^ ((∑ e, N e) + Fintype.card (Quotient (fkClusterSetoid src dst (fun e => decide (0 < N e)))) - Fintype.card V)
      else 0 := by
  have h := card_twoSheetBoundary_zero (src ∘ ((Sigma.fst : CurrentOccurrence N → E))) (dst ∘ ((Sigma.fst : CurrentOccurrence N → E))) (s ∘ ((Sigma.fst : CurrentOccurrence N → E)))
  rw [binaryIncidence_currentOccurrence_one, fkClusterSetoid_currentOccurrence,
    card_currentOccurrence] at h
  simp only [Function.comp_apply, sum_currentOccurrence_component] at h
  -- The generic and sigma domains synthesize different equality tests.
  simpa only [← Nat.card_eq_fintype_card] using h

/-- Even without first restricting to even degrees, at each fixed current
the cover count is the ordinary count times the component test. -/
theorem card_twoSheetBoundary_currentOccurrence_eq_ite :
    Fintype.card {x // twoSheetBoundary (src ∘ ((Sigma.fst : CurrentOccurrence N → E))) (dst ∘ ((Sigma.fst : CurrentOccurrence N → E))) (s ∘ ((Sigma.fst : CurrentOccurrence N → E))) x = 0} =
      if ∀ c : Quotient (fkClusterSetoid src dst (fun e => decide (0 < N e))),
          (∑ e with Quotient.mk (fkClusterSetoid src dst (fun e => decide (0 < N e))) (dst e) = c, (N e : ZMod 2) * s e) = 0 then
        Fintype.card {x // twoSheetBoundary (src ∘ ((Sigma.fst : CurrentOccurrence N → E))) (dst ∘ ((Sigma.fst : CurrentOccurrence N → E))) 0 x = 0}
      else 0 := by
  have h := card_twoSheetBoundary_currentOccurrence_zero src dst 0 N
  rw [show (0 : E → ZMod 2) ∘ ((Sigma.fst : CurrentOccurrence N → E)) = 0 from rfl] at h
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, implies_true, and_true] at h
  rw [card_twoSheetBoundary_currentOccurrence_zero, h, ← ite_and]
  exact ite_congr (propext and_comm) (fun _ => rfl) (fun _ => rfl)

end Multiplicities

end TFIMCKG
