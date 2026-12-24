module

public import TFIMCKG.NewResults.Currents.Intersection
public import TFIMCKG.OrderedGraphTrotter

/-!
# Projected contact of two even subgraphs

Appendix I.2.2, p. 108, L4556. Sum the spatial edge labels over mesh
times in characteristic two. A nonzero intersection in this projection
gives a pair of occupied edges meeting the same rod, possibly at different
times.
-/

@[expose] public noncomputable section

namespace TFIMCKG

/-- Repeat a spatial seam at each time and leave temporal edges unmarked. -/
def spatialSeam {R E : Type} {M : ℕ} (p : E → Bool) : GraphFKEdge R E M → Bool
  | .inl (e, _) => p e
  | .inr _ => false

variable {R E : Type} {M : ℕ}

/-- Parity of the occupied copies of a spatial bond. -/
def spatialParity (A : GraphFKEdge R E M → Bool) (e : E) : ZMod 2 :=
  ∑ t : Fin (M + 1), binaryBit (A (.inl (e, t)))

theorem exists_time_of_spatialParity_ne_zero {A : GraphFKEdge R E M → Bool} {e : E}
    (h : spatialParity A e ≠ 0) : ∃ t, A (.inl (e, t)) = true := by
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨t, Bool.eq_true_of_ne_false fun hf => ht (by rw [hf, binaryBit_false])⟩

/-- Projection commutes with the boundary map. Each temporal edge contributes
twice at its rod, including on a one-slot mesh. -/
theorem binaryIncidence_spatialParity [Fintype R] [DecidableEq R] [Fintype E]
    (s d : E → R) (A : GraphFKEdge R E M → Bool) :
    binaryIncidence s d (spatialParity A) =
      binaryFiberSum Prod.fst
        (binaryIncidence (graphFKSrc s) (graphFKDst d) (binaryBit ∘ A)) := by
  simp only [binaryIncidence, LinearMap.add_apply, map_add, ← binaryFiberSum_comp]
  funext r
  simp only [Pi.add_apply, binaryFiberSum_apply, Finset.sum_filter, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  dsimp +instances only [Function.comp_apply, graphFKSrc, graphFKDst, spatialParity]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [add_add_add_comm, ZModModule.add_self, add_zero]

namespace SpatialGrid

theorem flux_spatialParity [Fintype R] (A : GraphFKEdge R (R ⊕ R) M → Bool)
    (p : R ⊕ R → Bool) :
    flux (spatialParity A) p = seamCharge A (spatialSeam p) := by
  simp only [flux, spatialParity, seamCharge, Fintype.sum_sum_type, Fintype.sum_prod_type,
    spatialSeam, binaryBit_false, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_mul]

/-- Independent binary charges force an occupied edge of each graph on a common rod. -/
theorem Periods.contact {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {M : ℕ}
    {G : SpatialGrid R} {p q : R ⊕ R → Bool} (hp : G.Periods p q)
    {A B : GraphFKEdge R (R ⊕ R) M → Bool}
    (hA : binaryIncidence (graphFKSrc src) (graphFKDst G.dst) (binaryBit ∘ A) = 0)
    (hB : binaryIncidence (graphFKSrc src) (graphFKDst G.dst) (binaryBit ∘ B) = 0)
    (hne : seamCharge A (spatialSeam p) * seamCharge B (spatialSeam q) +
      seamCharge A (spatialSeam q) * seamCharge B (spatialSeam p) ≠ 0) :
    ∃ e f, A e = true ∧ B f = true ∧ (graphFKDst G.dst e).1 = (graphFKSrc src f).1 := by
  have hA' : binaryIncidence src G.dst (spatialParity A) = 0 := by
    rw [binaryIncidence_spatialParity, hA, map_zero]
  have hB' : binaryIncidence src G.dst (spatialParity B) = 0 := by
    rw [binaryIncidence_spatialParity, hB, map_zero]
  have h := hp.intersection hA' hB'
  change G.cup (spatialParity A) (spatialParity B) = _ at h
  simp only [cup_eq_sum, flux_spatialParity] at h
  obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne hne)
  obtain ⟨t, ht⟩ := exists_time_of_spatialParity_ne_zero (left_ne_zero_of_mul he)
  obtain ⟨u, hu⟩ := exists_time_of_spatialParity_ne_zero (right_ne_zero_of_mul he)
  exact ⟨.inl (e, t), .inl (G.dualEdge e, u), ht, hu, by cases e <;> rfl⟩

end SpatialGrid
end TFIMCKG
