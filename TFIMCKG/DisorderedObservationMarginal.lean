module
public import TFIMCKG.DisorderedObservationQuantumLimit
/-! Trace-norm endpoint on the actual observation register, obtained
from the already proven arbitrary noncommuting trace tests by duality. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator Kronecker

variable {B E W : Type*} [Fintype B] [Fintype E] [Fintype W]
    [DecidableEq B] [DecidableEq E] [DecidableEq W]

def disorderedObservationPartialTrace (X : Matrix ((B×E)×W) ((B×E)×W) ℂ) : Matrix B B ℂ :=
  fun a b=>∑ c : E,∑ w : W,X ((a,c),w) ((b,c),w)

omit [Fintype B] [DecidableEq B] [DecidableEq E] [DecidableEq W] in
theorem disorderedObservationPartialTrace_sub (X Y : Matrix ((B×E)×W) ((B×E)×W) ℂ) :
    disorderedObservationPartialTrace (X-Y)=
      disorderedObservationPartialTrace X-disorderedObservationPartialTrace Y := by
  ext x y
  simp [disorderedObservationPartialTrace,Matrix.sub_apply,Finset.sum_sub_distrib]

omit [DecidableEq B] in
theorem disorderedObservationPartialTrace_dual (X : Matrix ((B×E)×W) ((B×E)×W) ℂ)
    (O : Matrix B B ℂ) :
    (((O⊗ₖ(1 : Matrix E E ℂ))⊗ₖ(1 : Matrix W W ℂ))*X).trace =
      (O*disorderedObservationPartialTrace X).trace := by
  unfold Matrix.trace Matrix.diag
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply]
  have hEntry (a : B) (c : E) (w : W) :
      (∑ z : (B×E)×W,((O⊗ₖ(1 : Matrix E E ℂ))⊗ₖ(1 : Matrix W W ℂ))
          ((a,c),w) z * X z ((a,c),w)) =
        ∑ b : B,O a b*X ((b,c),w) ((a,c),w) := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single w]
      · simp
      · intro w' _ hw
        simp [Ne.symm hw]
      · simp
    · intro c' _ hc
      simp [Matrix.one_apply,Ne.symm hc]
    · simp
  change (∑ ac : B×E,∑ w : W,∑ z : (B×E)×W,
      ((O⊗ₖ(1 : Matrix E E ℂ))⊗ₖ(1 : Matrix W W ℂ)) (ac,w) z * X z (ac,w))=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [hEntry,disorderedObservationPartialTrace,Finset.mul_sum]
  have hS : (∑ c : E,∑ w : W,∑ b : B,O a b*X ((b,c),w) ((a,c),w)) =
      ∑ c : E,∑ b : B,∑ w : W,O a b*X ((b,c),w) ((a,c),w) := by
    exact Finset.sum_congr rfl (fun c _=>Finset.sum_comm)
  rw [hS,Finset.sum_comm]

variable {L : ℕ}

def disorderedPhysicalObservationMarginal (U : Finset (Site L)) (P : Finset U)
    (X : SpinCutMatrix (Site L)) : SpinCutMatrix (SpinOutside P) :=
  disorderedObservationPartialTrace
    (exteriorRegisterReindex (disorderedObservationRegister (E:=SpinConfig (SpinOutside U)) P)
      (exteriorRegisterReindex (disorderedMeshRegister U) X))

theorem disorderedPhysicalObservationMarginal_dual (U : Finset (Site L)) (P : Finset U)
    (X : SpinCutMatrix (Site L)) (O : SpinCutMatrix (SpinOutside P)) :
    (O*disorderedPhysicalObservationMarginal U P X).trace =
      (disorderedNestedObservation U P O*X).trace := by
  unfold disorderedPhysicalObservationMarginal
  rw [←disorderedObservationPartialTrace_dual,←disorderedObservation_reindex_mark P O]
  let R := exteriorRegisterReindex (disorderedObservationRegister (E:=SpinConfig (SpinOutside U)) P)
  let Q := exteriorRegisterReindex (disorderedMeshRegister U)
  let Y := ((1 : SpinCutMatrix (SpinOutside U))⊗ₖspinEmbedExterior P O)
  change (R Y * R (Q X)).trace=(disorderedNestedObservation U P O*X).trace
  have hProd : R Y * R (Q X)=R (Y*Q X) := (R.map_mul Y (Q X)).symm
  rw [hProd]
  have hTr : (R (Y*Q X)).trace=(Y*Q X).trace := exteriorRegisterReindex_trace _ _
  rw [hTr]
  have hY : Q (disorderedNestedObservation U P O)=Y :=
    disorderedRegister_reindex_interior U (spinEmbedExterior P O)
  rw [←hY]
  have hProd' : Q (disorderedNestedObservation U P O)*Q X =
      Q (disorderedNestedObservation U P O*X) := (Q.map_mul _ _).symm
  rw [hProd']
  exact exteriorRegisterReindex_trace _ _

theorem disorderedPhysicalObservationMarginal_traceNorm (U : Finset (Site L)) (P : Finset U)
    (X : SpinCutMatrix (Site L)) (C : ℝ) (hC : 0≤C)
    (h : ∀ O : SpinCutMatrix (SpinOutside P),‖O‖≤1 →
      ‖(disorderedNestedObservation U P O*X).trace‖≤C) :
    matrixTraceNorm (disorderedPhysicalObservationMarginal U P X)≤C := by
  unfold matrixTraceNorm
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro O
  change ‖(O*disorderedPhysicalObservationMarginal U P X).trace‖≤C*‖O‖
  by_cases hzero : O=0
  · simp [hzero]
  · have hn : 0<‖O‖ := norm_pos_iff.mpr hzero
    let A := ((‖O‖)⁻¹:ℂ) • O
    have hA : ‖A‖=1 := by
      unfold A
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,inv_mul_cancel₀ hn.ne']
    have hBound := h A hA.le
    rw [←disorderedPhysicalObservationMarginal_dual U P X A] at hBound
    unfold A at hBound
    rw [Matrix.smul_mul,Matrix.trace_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hn,←div_eq_inv_mul,div_le_iff₀ hn] at hBound
    exact hBound

end TFIMCKG
