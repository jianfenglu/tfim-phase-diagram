module

public import TFIMCKG.NewResults.Charge.Truncate
public import TFIMCKG.NewResults.Charge.Rods
public import TFIMCKG.NewResults.Charge.Hub
public import TFIMCKG.NewResults.Currents.Span

/-!
# A quantitative separation between cover and twist

Appendix I.6.1, pp. 114–115, L4736–4755. The two types of nonzero
winding are selected in opposite draws. Opening the rods costs only
the independent reserve on at most twice the cutoff plus one sites.
-/

public section
namespace TFIMCKG
open scoped Classical
namespace SpatialGrid

theorem Periods.opposite {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    {G : SpatialGrid R} {p q : R ⊕ R → Bool} (hp : G.Periods p q)
    {g : ℝ} (hg : 0 < g) {K : R ⊕ R → ℝ} (hK : 0 ≤ K) (M k : ℕ) :
    let D := fun r => signedRatio (graphFKSrc src) (graphFKDst G.dst)
        (graphFKCoupling M K g) (spatialSeam r)
    let x := D p
    let y := D q
    let z := D (fun e => p e ^^ q e)
    ((1-x+y-z)/4*((1-x-y+z)/4)-2*(1-x)^(k+1))*Real.exp (-4*g*(↑(2*k+1 : ℕ) : ℝ)) ≤
      G.coverRatio K g M p - x := by
  dsimp only
  rw [spatialSeam_xor]
  refine cover_sub_signedRatio_lower _ _ (graphFKCoupling_nonneg M K g hg hK)
    (spatialSeam p) (spatialSeam q) k (Real.exp_pos _).le ?_
  intro P B hP hB ha hb hc hd
  obtain ⟨S, hS, hs⟩ := hp.hub_rods P B hP hB ha hb hc hd
  have hm := reserveWeight_vertical hg M K S
  refine le_trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hS) (by nlinarith))) ?_
  rw [← hm, Subsingleton.elim (fun a b : GraphFKEdge R (R ⊕ R) M =>
    Classical.propDecidable (a = b)) (inferInstance : DecidableEq (GraphFKEdge R (R ⊕ R) M))]
  exact orderedMeasuredEventMass_mono _ (reserveWeight_nonneg _)
    (fun ω hω => coverMismatch_of_left _ _ _ hP ha.1 (hs ω hω))

end SpatialGrid

end TFIMCKG
