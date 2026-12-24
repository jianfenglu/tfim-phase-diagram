module
public import TFIMCKG.ExteriorTiltedNearPhysicalClock

/-! The LPPL scalar expectation at an arbitrary physical collar follows
from the exact verified dyadic envelopes, without imposing a new
condition on the exterior perturbation or on the resolution of ℓ. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator

theorem exterior_tilt_dyadic_predecessor (R₀ ell : ℕ) (hR₀ : 0<R₀) (hell : R₀≤ell) :
    ∃ j, exteriorDyadicRadius R₀ j≤ell ∧ ell<2*exteriorDyadicRadius R₀ j := by
  let r := exteriorDyadicRadius R₀
  have he : ∃ j,ell<r j :=
    ⟨ell+1, (Nat.lt_succ_self ell).trans_le (exterior_dyadic_radius_ge R₀ hR₀ _)⟩
  let N := Nat.find he
  have hN : ell<r N := Nat.find_spec he
  have hN₀ : N≠0 := by
    intro h
    rw [h] at hN
    exact (not_lt_of_ge hell) (by simpa [r,exteriorDyadicRadius] using hN)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hN₀
  have hp : r j≤ell := by
    apply Nat.le_of_not_gt
    apply Nat.find_min he
    change j<N
    omega
  have h2 : r N=2*r j := by
    rw [hj]
    simp only [r,exteriorDyadicRadius,Nat.succ_eq_add_one,pow_succ]
    ring
  exact ⟨j,hp,hN.trans_eq h2⟩

theorem exterior_tilted_physical_LPPL_undiscretized {L : ℕ}
    (b : Boundary) (x : Site L) (R₀ ℓ : ℕ) (hR₀ : 0<R₀) (hℓ : R₀≤ℓ)
    (Q X F : SpinCutMatrix (Site L)) (hQ : Q.IsHermitian) (hF : F.IsHermitian)
    (hFcut : F∈spinCutAlgebra ((spinLightConeBall b x ℓ:Set (Site L))ᶜ))
    (B a : ℝ) (hB : 0≤B) (ha : 0<a)
    (hLPPL : ∀j : ℕ,
      let e := exteriorRegisterReindex (spinRegisterSplit (spinLightConeBall b x (exteriorDyadicRadius R₀ j)))
      exteriorTiltTestEnvelope (e Q) (physicalEmbedding_hermitian e.toStarAlgHom hQ)
        (e X) (B*Real.exp (-a*(exteriorDyadicRadius R₀ j:ℝ)))) :
    |(((gibbsDensity (Q+F) (hQ.add hF)).matrix-(gibbsDensity Q hQ).matrix)*X).trace.re|≤
      B*Real.exp (-(a/2)*(ℓ:ℝ)) := by
  obtain ⟨j,hj,h2⟩ := exterior_tilt_dyadic_predecessor R₀ ℓ hR₀ hℓ
  let r := exteriorDyadicRadius R₀ j
  have hSub : (spinLightConeBall b x r:Set (Site L))⊆spinLightConeBall b x ℓ := by
    intro y hy
    exact (mem_spinLightConeBall_iff_dist b x y ℓ).mpr
      (((mem_spinLightConeBall_iff_dist b x y r).mp hy).trans_le hj)
  have hFs : F∈spinCutAlgebra ((spinLightConeBall b x r:Set (Site L))ᶜ) :=
    exterior_spinCut_mono (compl_subset_compl.mpr hSub) hFcut
  have h := exterior_tilted_centered_expectation_of_envelope (spinLightConeBall b x r)
    hQ (B*Real.exp (-a*(r:ℝ))) F hF hFs (hLPPL j)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply Real.exp_le_exp.mpr
  have hh : (ℓ:ℝ)<2*(r:ℝ) := by exact_mod_cast h2
  nlinarith only [mul_le_mul_of_nonneg_left hh.le ha.le]

end TFIMCKG
