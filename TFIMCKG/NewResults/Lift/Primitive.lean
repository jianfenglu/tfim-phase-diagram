module

public import TFIMCKG.NewResults.Currents.Intersection
public import TFIMCKG.NewResults.Lift.Label

/-!
# Half-winding of a spatial cycle with trivial binary periods

Appendix J.10.1, p. 144, L5476–5478, (J.47). A cycle with both binary
periods zero bounds a binary face function. Taking the integer boundary
of its zero-one representatives preserves the exact edge support.
Pair this boundary with the seam corrected by the sheet potential.
The result on each occupied edge is twice its lifted seam contribution,
so cancellation over the integers suffices before reducing modulo two.
-/

@[expose] public noncomputable section

namespace TFIMCKG.SpatialGrid

variable {R : Type} (G : SpatialGrid R)

/-- The positive seam crossings have zero signed sum around every face,
before reduction modulo two. -/
def IntFlat (p : R ⊕ R → Bool) : Prop :=
  ∀ r, ((p (.inl r)).toNat : ℤ) + (p (.inr (G.X r))).toNat =
    ((p (.inr r)).toNat : ℤ) + (p (.inl (G.Y r))).toNat

/-- Signed boundary coefficient at the edge `G.dualEdge e`. -/
private def faceBoundary (f : R → ZMod 2) : R ⊕ R → ℤ
  | .inl r => (f r).val - ((f (G.X r)).val : ℤ)
  | .inr r => (f (G.Y r)).val - ((f r).val : ℤ)

private theorem faceBoundary_cast (f : R → ZMod 2) (e : R ⊕ R) :
    (G.faceBoundary f e : ZMod 2) = G.gradient f e := by
  cases e <;>
    simp only [faceBoundary, gradient, src, dst, Sum.elim_inl, Sum.elim_inr, id_eq,
      Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, ZModModule.sub_eq_add, add_comm]

private theorem faceBoundary_eq_zero (f : R → ZMod 2) (e : R ⊕ R)
    (h : G.gradient f e = 0) : G.faceBoundary f e = 0 := by
  have he := CharTwo.add_eq_zero.mp h
  cases e with
  | inl r =>
    change f r = f (G.X r) at he
    rw [faceBoundary, he, sub_self]
  | inr r =>
    change f r = f (G.Y r) at he
    rw [faceBoundary, he, sub_self]

variable [Fintype R]

/-- Summation by parts around all faces. The two translations put the
four contributions with a common face coefficient into the same summand. -/
private theorem sum_faceBoundary_mul_eq_zero (f : R → ZMod 2) (a : R ⊕ R → ℤ)
    (ha : ∀ r, a (.inl r) + a (.inr (G.X r)) = a (.inr r) + a (.inl (G.Y r))) :
    ∑ e, G.faceBoundary f e * a (G.dualEdge e) = 0 := by
  simp only [Fintype.sum_sum_type, faceBoundary, dualEdge_inl, dualEdge_inr,
    sub_mul, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp G.X (fun r => ((f r).val : ℤ) * a (.inr r)),
    Equiv.sum_comp G.Y (fun r => ((f r).val : ℤ) * a (.inl r))]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← mul_sub, ← mul_add]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [sub_add_sub_comm, add_comm (a (.inr (G.X r))), ha, sub_self, mul_zero]

variable {G} {p q : R ⊕ R → Bool}

/-- Half-winding is zero for a consistently labeled spatial cycle whose
two binary periods vanish. No connectedness of the support is required. -/
theorem Periods.flux_liftedSeam_eq_zero [Nonempty R] (hp : G.Periods p q)
    (hi : G.IntFlat p) {D : R ⊕ R → ZMod 2} (hD : binaryIncidence src G.dst D = 0)
    (hp₀ : flux D p = 0) (hq₀ : flux D q = 0) {c : R → Bool}
    (hc : ∀ e, D e ≠ 0 → c (src e) = (c (G.dst e) ^^ p e)) :
    flux D (liftedSeam src p c) = 0 := by
  obtain ⟨f, hf⟩ := hp.exists_gradient ((G.flat_dual_iff D).mpr hD)
  have hp' := (G.cup_dual D (binaryBit ∘ p)).trans hp₀
  have hq' := (G.cup_dual D (binaryBit ∘ q)).trans hq₀
  rw [hp', hq', zero_smul, zero_smul, add_zero, add_zero] at hf
  have hd (e) : D (G.dualEdge e) = G.gradient f e := congrFun hf e
  -- Correct the integer seam by the sheet potential, including off the support.
  let a := fun e => ((p e).toNat : ℤ) + (c (src e)).toNat - (c (G.dst e)).toNat
  let b := liftedSeam src p c
  have ha (r : R) : a (.inl r) + a (.inr (G.X r)) = a (.inr r) + a (.inl (G.Y r)) := by
    simp only [a, src, dst, Sum.elim_inl, Sum.elim_inr, id_eq, G.commute]
    have h := hi r
    omega
  have hb (e) : G.faceBoundary f e * a (G.dualEdge e) =
      2 * (G.faceBoundary f e * (b (G.dualEdge e)).toNat) := by
    by_cases he : D (G.dualEdge e) = 0
    · rw [G.faceBoundary_eq_zero f e ((hd e).symm.trans he), zero_mul, zero_mul, mul_zero]
    have he' : a (G.dualEdge e) = 2 * ((b (G.dualEdge e)).toNat : ℤ) := by
      unfold a b liftedSeam
      rw [hc _ he]
      cases p (G.dualEdge e) <;> cases c (G.dst (G.dualEdge e)) <;> decide
    rw [he', mul_left_comm]
  have hz := G.sum_faceBoundary_mul_eq_zero f a ha
  simp only [hb, ← Finset.mul_sum] at hz
  have hs := (mul_eq_zero.mp hz).resolve_left (by decide)
  have hcast := congrArg (fun n : ℤ => (n : ZMod 2)) hs
  have bit (u : Bool) : (u.toNat : ZMod 2) = binaryBit u := by cases u <;> decide
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero, bit,
    faceBoundary_cast, ← hd] at hcast
  exact (Equiv.sum_comp G.dualEdge (fun e => D e * binaryBit (b e))).symm.trans hcast

/-- Spatial form of (J.47). If every cycle supported on `U` has even first
winding, then every such cycle of even second winding has zero lift bit. -/
theorem Periods.spatial_liftBit_eq_zero [DecidableEq R] [Nonempty R] (hp : G.Periods p q)
    (hi : G.IntFlat p) {P U : R ⊕ R → Bool}
    (hU : ∀ D, binaryIncidence src G.dst (binaryBit ∘ D) = 0 → D ≤ U → seamCharge D p = 0)
    (hP : binaryIncidence src G.dst (binaryBit ∘ P) = 0) (hu : P ≤ U)
    (hq : seamCharge P q = 0) : liftBit src G.dst p P U = 0 := by
  obtain ⟨c, hc⟩ := (fkTwistCompatible_iff_cycle src G.dst U p).mpr hU
  rw [liftBit_eq src G.dst p hP hu hc]
  refine hp.flux_liftedSeam_eq_zero hi hP (hU P hP hu) hq (c := c) ?_
  intro e he
  refine hc e (Bool.le_iff_imp.mp (hu e) ?_)
  exact Bool.eq_true_of_ne_false fun h => he (by rw [Function.comp_apply, h, binaryBit_false])

end TFIMCKG.SpatialGrid
