module
public import TFIMCKG.CriticalSeparatedGap
public import TFIMCKG.CriticalPeriodicExit
/-! The separated sweep signal is exactly the absolute value of the finite
quantum Gibbs Born correlation supplied by the random-cluster calculation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
theorem tfimSeparatedSignal_eq_abs_born (L : ℕ) (b : Boundary) (K g : ℝ) (x y : Site L) :
    tfimSeparatedSignal L b K g x y=|criticalBornCorrelation L b K g x y| := by
  classical
  let Q := hamiltonian L b K g
  let hQ := hamiltonian_isHermitian L b K g
  let ρ := gibbsState Q hQ
  have hz (i : Site L) : pauliZ i=Matrix.diagonal (fun s : SpinConfig (Site L) => (spin (s i):ℂ)) := by
    ext s t; by_cases h : s=t <;> simp [pauliZ,h]
  have hdiag (s : SpinConfig (Site L)) : (orderedGibbsMass Q hQ s:ℂ)=ρ s s := by
    have hp : 0<ρ s s := (gibbsState_posDef Q hQ).diag_pos
    exact Complex.ext rfl (Complex.pos_iff.mp hp).2
  dsimp only [tfimSeparatedSignal]
  rw [physicalMagneticRead_gibbs,physicalMagneticRead_gibbs,gaussian_magnetic_left_inner,hz,hz,Matrix.diagonal_mul_diagonal]
  change ‖(ρ * Matrix.diagonal _).trace‖=_
  have eq : (ρ * Matrix.diagonal (fun s : SpinConfig (Site L) => (spin (s x):ℂ)*(spin (s y):ℂ))).trace=
      (criticalBornCorrelation L b K g x y:ℂ) := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_diagonal,criticalBornCorrelation,Complex.ofReal_sum,Complex.ofReal_mul]
    apply Finset.sum_congr rfl; intro s _
    rw [←hdiag]; ring
  rw [eq,Complex.norm_real,Real.norm_eq_abs]
end TFIMCKG
