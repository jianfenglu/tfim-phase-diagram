module
public import TFIMCKG.RegionalDuhamel
public import TFIMCKG.TraceMixing
import all TFIMCKG.TraceMixing
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional

/-! Finite-time duality and sharp contraction against normalized positive
states, in the paper's operator and trace norms and exact state evolution. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

private def trRight (B : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] ℂ :=
  ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulRight ℂ B)).toContinuousLinearMap
private def trLeft (A : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] ℂ :=
  ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ A)).toContinuousLinearMap

omit [Nonempty n] in
/-- The project's dual definition of trace norm agrees with the trace
on positive normalized states, including rank-deficient states. -/
theorem matrixTraceNorm_posSemidef_one {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace=1) :
    matrixTraceNorm ρ=1 := by
  let R := CFC.sqrt ρ
  have hr : Rᴴ=R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hs : R*R=ρ := CFC.sqrt_mul_sqrt_self _ hρ.nonneg
  have hpos (B : Matrix n n ℂ) (hB : 0≤B) : 0≤trRight ρ B := by
    change 0≤(B*ρ).trace
    rw [←hs,←Matrix.mul_assoc,Matrix.trace_mul_cycle]
    have hb := (Matrix.nonneg_iff_posSemidef.mp hB).conjTranspose_mul_mul_same R
    rw [hr] at hb
    exact hb.trace_nonneg
  let f : Matrix n n ℂ →P[ℂ] ℂ := { trRight ρ with
    monotone' := fun a b hab=>by
      change trRight ρ a ≤ trRight ρ b
      exact sub_nonneg.mp (by simpa only [map_sub] using hpos (b-a) (sub_nonneg.mpr hab)) }
  have hh := f.ofReal_opNorm_eq_map_one
  change (matrixTraceNorm ρ : ℂ)=(1*ρ).trace at hh
  rw [one_mul,ht] at hh
  exact_mod_cast hh

omit [Nonempty n] in
private theorem expTraceDual (T S : Matrix n n ℂ →L[ℂ] Matrix n n ℂ)
    (hd : ∀X Y,(X*T Y).trace=(S X*Y).trace) (X Y : Matrix n n ℂ) :
    (X*NormedSpace.exp T Y).trace=(NormedSpace.exp S X*Y).trace := by
  have hpow (k : ℕ) (A B : Matrix n n ℂ) : (A*(T^k) B).trace=((S^k) A*B).trace := by
    induction k generalizing A B with
    | zero=>simp
    | succ k ih=>rw [pow_succ' T,pow_succ S,mul_apply_eq_comp,mul_apply_eq_comp,hd,ih]
  let a := (trLeft X).comp (ContinuousLinearMap.apply ℂ _ Y)
  let b := (trRight Y).comp (ContinuousLinearMap.apply ℂ _ X)
  change a (NormedSpace.exp T)=b (NormedSpace.exp S)
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℂ)) T,congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℂ)) S,
    a.map_tsum (NormedSpace.expSeries_summable' T),b.map_tsum (NormedSpace.expSeries_summable' S)]
  apply tsum_congr;intro k
  simp only [map_smul]
  exact congrArg ((k.factorial:ℂ)⁻¹ • ·) (hpow k X Y)

omit [Nonempty n] in
theorem gaussianStateEvolution_eq_physical_exp {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (t : ℝ) (ρ : Matrix n n ℂ) :
    gaussianStateEvolution hQ p t ρ =
      NormedSpace.exp ((t:ℂ) • (gaussianGeneratorLinearMap hQ p).toContinuousLinearMap) ρ := by
  let E := gaussianVectorizeEquiv n
  let T := (t:ℂ) • (gaussianGeneratorLinearMap hQ p).toContinuousLinearMap
  let S := (t:ℂ) • (gaussianUnweightedVectorGenerator hQ p).toContinuousLinearMap
  let J := E.toLinearMap.toContinuousLinearMap
  have h (Y : Matrix n n ℂ) : J (T Y)= S (J Y) := by
    change E ((t:ℂ) • gaussianGeneratorLinearMap hQ p Y)=(t:ℂ) • E (gaussianGeneratorLinearMap hQ p (E.symm (E Y)))
    rw [map_smul,LinearEquiv.symm_apply_apply]
  have hh := endExp_intertwine T S J h ρ
  exact (E.symm_apply_eq).mpr hh.symm

/-- Duality of the two exact physical Gaussian evolutions at finite time,
not just a generator equality or a one-eigenmode identity. -/
theorem gaussianStateEvolution_trace_dual {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (t : ℝ) (X ρ : Matrix n n ℂ) :
    (X*gaussianStateEvolution hQ p t ρ).trace =
      (NormedSpace.exp (t • (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap) X*ρ).trace := by
  rw [gaussianStateEvolution_eq_physical_exp]
  apply expTraceDual
  intro A B
  change (A*((t:ℂ) • gaussianGenerator hQ p B)).trace=((t • gaussianHeisenbergLinearMap hQ p A)*B).trace
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) t (gaussianHeisenbergLinearMap hQ p A),gaussianHeisenbergLinearMap_apply hQ p hp,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_smul,trace_mul_gaussianGenerator]
  rfl

/-- A Heisenberg semigroup comparison in induced operator norm transfers
to the project trace norm on every Schrödinger input, with constant one. -/
theorem gaussianStateEvolution_trace_norm_diff {Q R : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (hR : R.IsHermitian) (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian)
    (t : ℝ) (ρ : Matrix n n ℂ) :
    let A := NormedSpace.exp (t • (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap)
    let B := NormedSpace.exp (t • (gaussianHeisenbergLinearMap hR p).toContinuousLinearMap)
    matrixTraceNorm (gaussianStateEvolution hQ p t ρ-gaussianStateEvolution hR p t ρ) ≤ ‖A-B‖*matrixTraceNorm ρ := by
  intro A B
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro X
  change ‖(X*(gaussianStateEvolution hQ p t ρ-gaussianStateEvolution hR p t ρ)).trace‖≤_
  rw [mul_sub,Matrix.trace_sub,gaussianStateEvolution_trace_dual hQ p hp,gaussianStateEvolution_trace_dual hR p hp]
  change ‖(A X*ρ).trace-(B X*ρ).trace‖≤_
  rw [←Matrix.trace_sub,←sub_mul]
  have hh := (norm_trace_mul_le_opNorm_mul_traceNorm ((A-B) X) ρ).trans
    (mul_le_mul_of_nonneg_right ((A-B).le_opNorm X) (norm_nonneg _))
  exact hh.trans_eq (by dsimp only [matrixTraceNorm];ring)

/-- Genuine stationarity of the finite-time state semigroup for all times
and any Hermitian list of proposals, without primitivity. -/
theorem gaussianStateEvolution_gibbs {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (t : ℝ) :
    gaussianStateEvolution hQ p t (gibbsState Q hQ)=gibbsState Q hQ := by
  rw [gaussianStateEvolution_eq_physical_exp]
  have h := endExp_apply_of_eigenvector ((t:ℂ) • (gaussianGeneratorLinearMap hQ p).toContinuousLinearMap)
    (gibbsState Q hQ) 0 (by change (t:ℂ) • gaussianGenerator hQ p (gibbsState Q hQ) = _;rw [gaussianGenerator_gibbsState_eq_zero hQ p hp];simp)
  simpa using h

end TFIMCKG
