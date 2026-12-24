module
public import TFIMCKG.CriticalGaussianClockMeasure
public import TFIMCKG.CriticalGaussianPairedCutSupport
public import TFIMCKG.CriticalDissipativePhysicalShells

/-! The actual TFIM input family for nested Lindblad shell propagation.
The zero cut is zero, and the outermost truncation is exactly the
uncut Gaussian jump in either boundary, not a limiting replacement. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator CStarAlgebra

def criticalTFIMDarkCutMatrixFamily (L : ℕ) (b : Boundary) (K g : ℝ)
    (x : Site L) (r : ℕ) (θ : Fin 3×(ℝ×ℝ)) : SpinCutMatrix (Site L×Bool) :=
  if r=0 then 0 else criticalGaussianPairedJumpMatrix
    (spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g)
    (pauliProposals L (x,θ.1)) θ.2.1 θ.2.2

theorem criticalTFIMDarkCutMatrixFamily_zero (L : ℕ) (b : Boundary) (K g : ℝ)
    (x : Site L) (θ : Fin 3×(ℝ×ℝ)) :
    criticalTFIMDarkCutMatrixFamily L b K g x 0 θ=0 := by
  simp [criticalTFIMDarkCutMatrixFamily]

theorem criticalTFIMDarkCutMatrixFamily_action (L : ℕ) (b : Boundary) (K g : ℝ)
    (x : Site L) (r : ℕ) (hr : 0<r) (θ : Fin 3×(ℝ×ℝ)) :
    exteriorLRPairedMap (Site L) (criticalTFIMDarkCutMatrixFamily L b K g x r θ)=
      tfimCriticalDarkCutJump L b K g x r θ.1 θ.2.1 θ.2.2 := by
  unfold criticalTFIMDarkCutMatrixFamily
  rw [ite_eq_right hr.ne',criticalGaussianPairedJumpMatrix_eq_CKG]
  rfl

theorem criticalTFIMDarkCutMatrixFamily_support (L : ℕ) (b : Boundary) (K g : ℝ)
    (x : Site L) (r k : ℕ) (hk : k≤r+1) (θ : Fin 3×(ℝ×ℝ)) :
    let X := spinLightConeBall b x (r+1)
    let J := exteriorLRPairedMap (Site L) (criticalTFIMDarkCutMatrixFamily L b K g x k θ)
    exteriorDoubledLocalCLM (X:Set (Site L)) J ∧
      exteriorDoubledLocalCLM (X:Set (Site L)) (star J) := by
  let X := spinLightConeBall b x (r+1)
  by_cases h0 : k=0
  · subst k
    change exteriorDoubledLocalCLM (X:Set (Site L)) _ ∧
      exteriorDoubledLocalCLM (X:Set (Site L)) _
    rw [criticalTFIMDarkCutMatrixFamily_zero,map_zero,ContinuousLinearMap.star_eq_adjoint,map_zero]
    have h : exteriorDoubledLocalCLM (X:Set (Site L)) (0:TFIMCellOp L) := by
      have h₁ := exterior_doubled_local_clm_one (ι:=Site L) (X:Set (Site L))
      simpa using exterior_doubled_local_clm_sub h₁ h₁
    exact ⟨h,h⟩
  · have hk0 : 0<k := Nat.pos_of_ne_zero h0
    simp only [criticalTFIMDarkCutMatrixFamily_action L b K g x k hk0]
    have hS : (spinLightConeBall b x k:Set (Site L))⊆(X:Set (Site L)) := by
      intro y hy
      change y∈spinLightConeBall b x k at hy
      change y∈spinLightConeBall b x (r+1)
      exact (mem_spinLightConeBall_iff_dist b x y _).mpr
        ((mem_spinLightConeBall_iff_dist b x y _).mp hy |>.trans_le hk)
    obtain ⟨h₁,h₂⟩ := tfimCriticalDarkCutJump_support L b K g x k hk0 θ.1 θ.2.1 θ.2.2
    exact ⟨exterior_lr_doubled_support_mono hS h₁,exterior_lr_doubled_support_mono hS h₂⟩

theorem criticalTFIMDarkCutMatrixFamily_saturated (L : ℕ) (b : Boundary) (K g : ℝ)
    (x : Site L) (N : ℕ) (hN : exteriorLRBallSaturation (L:=L) b≤N)
    (θ : Fin 3×(ℝ×ℝ)) :
    exteriorLRPairedMap (Site L) (criticalTFIMDarkCutMatrixFamily L b K g x N θ)=
      tfimCriticalDarkJump L b K g x θ.1 θ.2.1 θ.2.2 := by
  have hn0 : 0<N := by
    unfold exteriorLRBallSaturation at hN
    omega
  have hB : spinLightConeBall b x N=Finset.univ := by
    exact Finset.coe_injective (by
      rw [Finset.coe_univ]
      exact exterior_lr_open_ball_saturated b x hN)
  rw [criticalTFIMDarkCutMatrixFamily_action L b K g x N hn0 θ]
  unfold tfimCriticalDarkCutJump tfimCriticalDarkJump
  rw [hB]
  have hH : spinInteriorHamiltonian (bonds L b) Finset.univ K g=hamiltonian L b K g := by
    rw [hamiltonian_eq_spinCut_sum]
    simp [spinInteriorHamiltonian,Finset.subset_univ]
  rw [hH]

end TFIMCKG
