module

public import TFIMCKG.NewResults.Bootstrap.Observable
public import TFIMCKG.NewResults.Bootstrap.SquareLink
public import TFIMCKG.NewResults.Bootstrap.TwoInsert
public import TFIMCKG.NewResults.Packing.Reversal

/-!
# A polynomial lower bound on the mass at half a square

For I.4, L4643–4661. Instead of estimating a path hitting probability,
test the genuine finite-mesh trace on two spins a quarter circle apart.
The first spin cancels in the product of the two Perron terms.
-/

public section
namespace TFIMCKG
open Filter

private theorem spin_cancel {K g : ℝ} {h M : ℕ}
    (S : TransferSpectrum (cylinderTransfer K g K h M)) (x y : Fin h) :
    (∑ z : RodColumn h M × RodColumn h M, spin (z.1 x 0) * spin (z.2 y 0) *
      (S.leadingEntry z * S.leadingEntry z)) = 0 := by
  let f := fun z : RodColumn h M × RodColumn h M => spin (z.1 x 0) * spin (z.2 y 0) *
    (S.leadingEntry z * S.leadingEntry z)
  have hrev (a : RodColumn h M) : S.vec (reverseColumn h M a) = S.vec a :=
    S.vec_eq_of_diag fun n => cylinderTransfer_power_reverse K g K n a a
  have he : ∑ z, f z = ∑ z, -f z := by
    refine Fintype.sum_equiv (Equiv.prodCongr (reverseColumn h M) (Equiv.refl _)) _ _
      fun z => ?_
    simp [f,TransferSpectrum.leadingEntry,spin_not,hrev]
  rw [Finset.sum_neg_distrib] at he
  change ∑ z, f z = 0
  linarith only [he]

theorem critical_quarter_mass (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r → ∀ᶠ M : ℕ in atTop,
      ∀ S : TransferSpectrum (cylinderTransfer K g K (4*r) M),
        c ≤ (r : ℝ)^2 * (4 * (∑ i, S.ratio i ^ (r+r)) * (1 + ∑ i, S.ratio i ^ (r+r))) := by
  intro K
  obtain ⟨c,hc,h⟩ := critical_square_mesh_link g hg
  refine ⟨c^2,by positivity, fun r hr => ?_⟩
  filter_upwards [h r hr] with M hM
  obtain ⟨x,y,hxy,hc'⟩ := hM
  intro S
  have hl := cylinderTwoPoint_quarter K g M hr x y hxy
  dsimp only at hl
  let C := disorderedIsingZeroTwoPoint (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (graphFKCoupling M (cylinderCoupling K K K) g) (x, (0 : Fin (M+1))) (y, 0)
  have hs (b : Bool) : spin b ^ 2 = 1 := by cases b <;> norm_num [spin]
  have hu := S.two_mark_bound (fun z => spin (z.1 x.2 0) * spin (z.2 y.2 0))
    (fun z => by simp only [mul_pow, hs, mul_one]) (spin_cancel S _ _)
    (n := r) (m := 3*r) (C := C) (by omega) (by omega)
    (by rw [show r + 3*r = 4*r by omega]; exact hl)
  refine (pow_le_pow_left₀ hc.le hc' 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)

end TFIMCKG
