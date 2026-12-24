module

public import TFIMCKG.NewResults.Walls.Cross
public import TFIMCKG.NewResults.Blocks.Leaf
import TFIMCKG.CriticalSimonTorusEmbedding
import TFIMCKG.SpinCutGeometry

/-!
# Neutral walls for a spatial block

Appendix K.4.2, L5662–5674. The overlap may have two components on
the torus. We can retain both in one induced graph with two common
faces. The exterior of the parent contributes only to the background.
-/

@[expose] public noncomputable section
namespace TFIMCKG

section Conditioning
variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
variable {S U V : Finset I} {w : (I → Y) → ℝ} {D : ℝ}

/-- It suffices to interchange the core *after* marginalizing the
overlap, and only for arrays which agree off the parent block. -/
theorem blockCross_of_fixed_exterior (hd : Disjoint U V) (hU : U ⊆ S)
    (h : ∀ p q : I → Y, (∀ x, x ∉ S → p x = q x) →
      let Z := blockPartition w (S \ (U ∪ V))
      Z p * Z q ≤ D * Z (U.piecewise q p) * Z (U.piecewise p q)) :
    BlockCross w S U V D := by
  let T := S \ (U ∪ V)
  have hT : T ⊆ S := Finset.sdiff_subset
  have hu : Disjoint U T := Finset.disjoint_left.mpr fun _ hi h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hi)
  have hv : Disjoint V T := Finset.disjoint_left.mpr fun _ hi h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hi)
  apply blockCross_of_partition hd hu hv
  intro η x y W
  let R (p : I → Y) := S.piecewise p η
  have he (p : I → Y) : W p = blockPartition w T (R p) := by
    refine Finset.sum_congr rfl fun z _ => congrArg w ?_
    funext i
    by_cases hi : i ∈ T
    · simp [R,hi,hT hi]
    by_cases hs : i ∈ S <;> simp [R,hi,hs]
  have hex (p q : I → Y) : R (U.piecewise q p) = U.piecewise (R q) (R p) := by
    funext i
    by_cases hi : i ∈ U
    · simp [R,hi,hU hi]
    by_cases hs : i ∈ S <;> simp [R,hi,hs]
  rw [he,he,he,he,hex,hex]
  exact h (R x) (R y) (by intro i hi; simp [R,hi])

end Conditioning

variable {L M : ℕ} {b : Boundary} {K g C : ℝ} {U V S : Finset (Site L)}

/-- Neutral wall log ratio for all the overlap components together. -/
def rodGridWall (b : Boundary) (K g : ℝ) (M : ℕ) (S U V : Finset (Site L)) :=
  overlapWallCost (fkTrotterSrc (b := b)) fkTrotterDst (fkTrotterCoupling K g)
    (graphPinColumns M (S \ (U ∪ V))) (graphPinColumns M U) (graphPinColumns M V)

theorem uncurry_rodPiecewise (U : Finset (Site L)) (x y : Site L → SlabTrace M) :
    Function.uncurry (U.piecewise x y) =
      (graphPinColumns M U).piecewise (Function.uncurry x) (Function.uncurry y) := by
  funext z
  rcases z with ⟨i,t⟩
  by_cases hi : i ∈ U <;> simp [Function.uncurry,hi,graphPinColumns,Finset.piecewise]

theorem blockPartition_rodGridWeight (b : Boundary) (K g : ℝ)
    (T : Finset (Site L)) (x : Site L → SlabTrace M) :
    blockPartition (rodGridWeight L b K g M) T x =
      blockPartition (disorderedIsingWeight (fkTrotterSrc (b := b)) fkTrotterDst
        (fkTrotterCoupling K g) 0) (graphPinColumns M T) (Function.uncurry x) := by
  refine Fintype.sum_equiv (Equiv.curry (Site L) (Fin (M+1)) Bool).symm _ _ ?_
  intro z
  simp only [rodGridWeight,uncurry_rodPiecewise,disorderedIsingWeight,Pi.zero_apply,
    zero_mul,Finset.sum_const_zero,Real.exp_zero,mul_one]
  rfl

theorem rodGridWeight_cross (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (hK : 0 ≤ K) (hg : 0 < g) (hU : U ⊆ S) (hd : Disjoint U V)
    (hs : ∀ i ∈ U, ∀ j ∈ V, adjacent b i j = false)
    (hc : rodGridWall b K g M S U V ≤ C) :
    BlockCross (rodGridWeight L b K g M) S U V (Real.exp (2*C)) := by
  let D := S \ (U ∪ V)
  have sep (e : FKTrotterEdge L M b) :
      (fkTrotterSrc e ∈ graphPinColumns M U → fkTrotterDst e ∉ graphPinColumns M V) ∧
      (fkTrotterDst e ∈ graphPinColumns M U → fkTrotterSrc e ∉ graphPinColumns M V) := by
    rcases e with ⟨e,t⟩ | ⟨i,t⟩
    · have h := simonSpatial_adjacent_of_bond e
      constructor
      · intro h₁ h₂
        exact Bool.false_ne_true ((hs _ (Finset.mem_product.mp h₁).1 _
          (Finset.mem_product.mp h₂).1).symm.trans h)
      · intro h₁ h₂
        rw [adjacent_symm_cut] at h
        exact Bool.false_ne_true ((hs _ (Finset.mem_product.mp h₁).1 _
          (Finset.mem_product.mp h₂).1).symm.trans h)
    · constructor <;> intro h₁ h₂ <;>
        exact Finset.disjoint_left.mp hd (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1
  apply blockCross_of_fixed_exterior hd hU
  intro p q hpq Z
  have he (z : GraphFKVertex (Site L) M) (hz : z ∉ graphPinColumns M D)
      (hu : z ∉ graphPinColumns M U) (hv : z ∉ graphPinColumns M V) :
      Function.uncurry p z = Function.uncurry q z := by
    rcases z with ⟨i,t⟩
    simp only [graphPinColumns, Finset.mem_product, Finset.mem_univ, and_true] at hz hu hv
    exact congrFun (hpq i (fun hi => hz (Finset.mem_sdiff.mpr
      ⟨hi, fun h => (Finset.mem_union.mp h).elim hu hv⟩))) t
  simp only [Z,blockPartition_rodGridWeight,uncurry_rodPiecewise]
  exact blockPartition_exchange_le hDSS (fkTrotterSrc (b := b)) fkTrotterDst
    (fkTrotterCoupling K g) (fkTrotterCoupling_nonneg hK hg) (graphPinColumns M D)
    (graphPinColumns M U) (graphPinColumns M V) (graphPinColumns_disjoint M hd)
    sep _ _ he hc

end TFIMCKG
