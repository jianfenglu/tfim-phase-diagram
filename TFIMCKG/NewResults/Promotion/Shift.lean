module

public import TFIMCKG.NewResults.Promotion.Symmetry
public import TFIMCKG.NewResults.Promotion.Transport

/-!
# Averaging the flag success probability over shifted skeletons

Appendix J.3.1 and J.3.3, pp. 122 and 124, L4961–4964 and L5012–5015.
For each fixed isometry we may move the second skeleton before thinning.
The two copies remain separately labeled, even for coincident shapes.
-/

public section
namespace TFIMCKG
open scoped Classical

/-- Apply the isometry to the second set of masks or to the shapes of its listed vertices. -/
theorem fairFlagSuccess_listedAt {w h M : ℕ} [NeZero w] (t : SkeletonPair w h M)
    (z : Bool × Fin w) (p : ℝ) :
    fairFlagSuccess (fun v x => visitsRod x (listedAt t z v)) p =
      fairFlagSuccess (fun v x => visitsRod x
        (listedShape (t.1, t.2.map (shiftShape z h M).toEmbedding) v)) p := by
  let e := (Equiv.refl ↥t.1).sumCongr (t.2.equivMap (shiftShape z h M).toEmbedding)
  refine fairFlagSuccess_equiv e ?_ p
  rintro (v | v) x <;> rfl

/-- A fixed shift of the second independent skeleton preserves the mean success probability. -/
theorem sum_iidMass_fairFlagSuccess_listedAt (w h M : ℕ) [NeZero w] [NeZero h]
    (K g p : ℝ) (z : Bool × Fin w) :
    letI : Fintype (Finset (CylinderShape w h M)) := inferInstance
    let μ := transverseSkeleton K g M w h
    (∑ t, iidMass μ t * fairFlagSuccess (fun v x => visitsRod x (listedAt t z v)) p) =
      ∑ t, iidMass μ t * fairFlagSuccess (fun v x => visitsRod x (listedShape t v)) p := by
  intro μ
  refine Eq.trans ?_ (sum_iidMass_map_shiftShape z K g
    (fun t => fairFlagSuccess (fun v x => visitsRod x (listedShape t v)) p))
  exact Finset.sum_congr rfl fun t _ =>
    congrArg (iidMass μ t * ·) (fairFlagSuccess_listedAt t z p)

end TFIMCKG
