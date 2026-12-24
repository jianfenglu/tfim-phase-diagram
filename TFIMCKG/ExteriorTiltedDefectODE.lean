module
public import TFIMCKG.ExteriorTiltedStepGronwall
public import TFIMCKG.ExteriorGibbsSourceDerivative

/-! Exact differentiated tilted defect (6.5). All operators are on the
true doubled Hilbert space; the restricted drift cancels, while the
exterior complement and the normalized source differences are kept. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Topology
variable {v : Type*} [Fintype v] [DecidableEq v] [Nonempty v]

theorem exterior_tilt_transported_projection_derivative
    (U T : ℝ→ExteriorTiltPathOp v) (n : ExteriorTiltPathOp v)
    {s : ℝ} {I : Set ℝ}
    (hU : HasDerivWithinAt U (T s*U s) I s) (hT : star (T s)=-T s) :
    let D s := U s*n*star (U s)
    HasDerivWithinAt D (T s*D s-D s*T s) I s := by
  intro D
  have hh := (hU.mul_const n).mul hU.star
  have he : T s*U s*n*star (U s)+U s*n*star (T s*U s)=T s*D s-D s*T s := by
    rw [star_mul,hT]
    unfold D
    apply ContinuousLinearMap.ext
    intro y
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply,map_neg,sub_eq_add_neg]
  change HasDerivWithinAt D _ I s at hh
  exact he ▸ hh

theorem exterior_tilt_defect_step_derivative
    (U T Gin Gout S : ℝ→ExteriorTiltPathOp v) (n : ExteriorTiltPathOp v)
    (Ω : ℝ→EuclideanSpace ℂ v) {s : ℝ} {I : Set ℝ}
    (hU : HasDerivWithinAt U (T s*U s) I s)
    (hT : star (T s)=-T s) (hPart : T s=Gin s+Gout s)
    (hΩ : HasDerivWithinAt Ω (S s (Ω s)) I s) :
    let D s := U s*n*star (U s)
    let z s := D s (Ω s)
    let err s := (Gout s*D s-D s*Gout s) (Ω s) + (D s*(S s-Gin s)) (Ω s)
    HasDerivWithinAt z (Gin s (z s)+err s) I s := by
  intro D z err
  let V := EuclideanSpace ℂ v
  have hD := exterior_tilt_transported_projection_derivative U T n hU hT
  let E : ExteriorTiltPathOp v→L[ℝ](V→L[ℝ]V) :=
    ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  have hh := (E.hasFDerivAt.comp_hasDerivWithinAt s hD).clm_apply hΩ
  change HasDerivWithinAt z ((T s*D s-D s*T s) (Ω s)+D s (S s (Ω s))) I s at hh
  have he : (T s*D s-D s*T s)+(D s*S s)=
      Gin s*D s+((Gout s*D s-D s*Gout s)+(D s*(S s-Gin s))) := by
    rw [hPart]
    apply ContinuousLinearMap.ext
    intro y
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply,map_add,map_sub]
    abel
  have hEval := congrArg (fun A : ExteriorTiltPathOp v=>A (Ω s)) he
  change (T s*D s-D s*T s) (Ω s)+D s (S s (Ω s))=Gin s (z s)+err s at hEval
  exact hEval ▸ hh

end TFIMCKG
