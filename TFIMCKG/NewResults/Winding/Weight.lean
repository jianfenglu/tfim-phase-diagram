module

public import TFIMCKG.NewResults.Transfer.Seam
public import TFIMCKG.NewResults.Slab.Donor

/-!
# The square spin measure on the forward graph

I.3.3, L4625–4634. Match the two-point functions on the forward
and unoriented edge lists before invoking the subcritical donor.
-/

public section
namespace TFIMCKG

variable {L M : ℕ}

private theorem sum_bonds_eq_forward (b : Boundary) (hL : 3 ≤ L) (K : ℝ)
    (z : Site L → SlabTrace M) :
    (∑ e : ↥(bonds L b), rodBondAction K e z) =
      ((∑ i, ∑ j, traceProduct (axialCoupling K (seamStrength b K) i)
        (z (i,j)) (z (finRotate L i,j))) +
       (∑ i, ∑ j, traceProduct (axialCoupling K (seamStrength b K) j)
        (z (i,j)) (z (i,finRotate L j)))) := by
  let A := BlockAxis.id L b
  let F (x y : Site L) := traceProduct K (z x) (z y) / 2
  have he (e : ↥(bonds L b)) : F (spinSpatialSrc e) (spinSpatialDst e) +
      F (spinSpatialDst e) (spinSpatialSrc e) = rodBondAction K e z := by
    dsimp [F]
    rw [traceProduct_comm K (z (spinSpatialDst e)), add_halves]
    rfl
  have hp (i j : Fin L) : (∑ x, if adjacent b (i,j) x then F (i,j) x else 0) =
      (∑ k, if coordinateNeighbor b i k then F (i,j) (k,j) else 0) +
      (∑ l, if coordinateNeighbor b j l then F (i,j) (i,l) else 0) :=
    A.sum_adjacent_point A false (by omega) (by omega) i j (F (i,j))
      (by simp [A,blockRectangle])
  have hb := sum_adjacent_eq_sum_bonds b F
  simp only [he] at hb
  rw [← hb, Fintype.sum_prod_type]
  simp only [hp, Finset.sum_add_distrib, F]
  congr 1
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      sum_traceProduct_coordinateNeighbor b (fun _ => hL) K (fun i => z (i,j))
  · exact Finset.sum_congr rfl fun i _ =>
      sum_traceProduct_coordinateNeighbor b (fun _ => hL) K (fun j => z (i,j))

theorem rodGridWeight_eq_cylinder (b : Boundary) (hL : 3 ≤ L) (K g : ℝ)
    (z : Site L → SlabTrace M) :
    rodGridWeight L b K g M z =
      Real.exp (cylinderAction K g (seamStrength b K) (seamStrength b K) z) := by
  rw [rodGridWeight_eq_exp, sum_bonds_eq_forward b hL, cylinderAction_split,
    Fintype.sum_prod_type]

theorem cylinderTwoPoint_eq (hL : 3 ≤ L) (K g : ℝ) (x y : GraphFKVertex (Site L) M) :
    disorderedIsingZeroTwoPoint (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g) x y =
    disorderedIsingZeroTwoPoint (fkTrotterSrc (b := .periodic)) fkTrotterDst
      (fkTrotterCoupling K g) x y := by
  have he : disorderedIsingWeight (graphFKSrc (M := M) (cylinderSrc (w := L) (h := L)))
      (graphFKDst cylinderDst) (graphFKCoupling M (cylinderCoupling K K K) g) (fun _ => 0) =
      disorderedIsingWeight (fkTrotterSrc (b := .periodic)) fkTrotterDst
        (fkTrotterCoupling K g) (fun _ => 0) := by
    funext u
    have hx := rodGridWeight_eq_cylinder .periodic hL K g (Function.curry u)
    rw [cylinderAction_exp] at hx
    simp only [disorderedIsingWeight,zero_mul,Finset.sum_const_zero,Real.exp_zero,mul_one]
    exact hx.symm
  rw [disorderedIsingZeroTwoPoint,disorderedIsingZeroTwoPoint,
    disorderedIsingMean,disorderedIsingMean,he]

end TFIMCKG
