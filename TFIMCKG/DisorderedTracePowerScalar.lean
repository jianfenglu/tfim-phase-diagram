module
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Basic.Real.Basic
/-! The scalar spectral-weight step of the same-mesh trace-power
compression estimate. Multiplicities are carried by squared overlaps
between the two orthonormal bases. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

theorem disorderedPinchedPower_of_spectralWeights {I J : Type*} [Fintype I] [Fintype J]
    (w : I→J→ℝ) (h₀ : ∀ i j,0≤w i j) (hRow : ∀ i,∑ j,w i j=1)
    (hColumn : ∀ j,∑ i,w i j=1) (eigen : J→ℝ) (heigen : ∀ j,0≤eigen j)
    (M : ℕ) :
    (∑ i,(∑ j,w i j*eigen j)^M)≤∑ j,(eigen j)^M := by
  have h (i : I) : (∑ j,w i j*eigen j)^M ≤ ∑ j,w i j*(eigen j)^M := by
    simpa only [smul_eq_mul] using
      ((convexOn_pow M : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ=>x^M)).map_sum_le
        (t:=Finset.univ) (w:=w i) (p:=eigen)
        (fun j _=>h₀ i j) (hRow i) (fun j _=>heigen j))
  refine (Finset.sum_le_sum (fun i _=>h i)).trans_eq ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_mul,hColumn j,one_mul]

end TFIMCKG
