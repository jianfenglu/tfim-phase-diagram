module
public import TFIMCKG.ExteriorRegionalStripBound
public import TFIMCKG.EntropyProduction

/-! Square-root entropy-production comparison with unit constant for
the *actual* Gaussian channel, with all proposals covered including
nonprimitive regional families and arbitrary finite reference carriers. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

theorem exterior_regional_gaussian_strip_midpoint {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (ρ : FaithfulDensityMatrix n)
    (t : ℝ) (ht : 0≤t) :
    let Y := CFC.sqrt ρ.matrix
    regionalEntropyStrip Q (regionalStateExp hQ p t) ρ (1/2:ℂ)=
      (((Y*regionalDoubleExp hQ p t Y).trace.re:ℝ):ℂ) := by
  intro Y
  have hPlus : regionalExpo (matrixLog ρ.matrix ρ.posDef) (1/2)=Y := exterior_half_log_sqrt ρ
  have hMinus : regionalExpo (matrixLog ρ.matrix ρ.posDef) (1-1/2)=Y := by
    rw [show (1:ℂ)-1/2=1/2 by ring,hPlus]
  rw [exterior_regional_strip_parts]
  change ((regionalExpo Q ((1/2)/2)*regionalExpo (matrixLog ρ.matrix ρ.posDef) (1/2)*
      regionalExpo Q ((1/2)/2))*
      regionalStateExp hQ p t (regionalExpo Q (-((1/2)/2))*
        regionalExpo (matrixLog ρ.matrix ρ.posDef) (1-1/2)*regionalExpo Q (-((1/2)/2)))).trace=_
  rw [hPlus,hMinus,show ((1/2:ℂ)/2)=1/4 by ring,show (-(1/4:ℂ))=(-1/4) by ring]
  let P := regionalExpo Q (1/4)
  let V := regionalExpo Q (-1/4)
  let T := regionalStateExp hQ p t
  let H := regionalDoubleExp hQ p t
  change ((P*Y*P)*T (V*Y*V)).trace=(((Y*H Y).trace.re:ℝ):ℂ)
  have he : ((P*Y*P)*T (V*Y*V)).trace=(Y*(P*T (V*Y*V)*P)).trace := by
    rw [show (P*Y*P)*T (V*Y*V)=P*(Y*P*T (V*Y*V)) by noncomm_ring,
      Matrix.trace_mul_comm P]
    congr 1
    noncomm_ring
  have hh : P*T (V*Y*V)*P=H Y := exterior_regional_double_from_state hQ p hp t Y
  rw [he,hh]
  have hY : Y.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)
  have hHY : (H Y).PosSemidef := exterior_doubled_heat_positive hQ p hp t ht Y hY
  symm
  apply Complex.conj_eq_iff_re.mp
  change star (Y*H Y).trace=(Y*H Y).trace
  rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hY.isHermitian.eq,hHY.isHermitian.eq,
    Matrix.trace_mul_comm]

def regionalEntropyTangent (A B : Matrix n n ℂ)
    (T : Matrix n n ℂ→L[ℂ]Matrix n n ℂ) : ℝ :=
  -((A*T B).trace.re)

theorem exterior_regional_entropy_tangent_deriv (A B : Matrix n n ℂ)
    (G : Matrix n n ℂ→L[ℂ]Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ=>regionalEntropyTangent A B (NormedSpace.exp (t • G)))
      (regionalEntropyTangent A B G) 0 := by
  let tr := (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap
  have hc : Continuous (regionalEntropyTangent A B) :=
    (Complex.continuous_re.comp (tr.continuous.comp
      (continuous_const.mul ((ContinuousLinearMap.apply ℂ (Matrix n n ℂ) B).continuous)))).neg
  apply exterior_semigroup_scalar_derivative _ hc ?_ ?_ G
  · intro P R
    unfold regionalEntropyTangent
    simp only [add_apply,mul_add,Matrix.trace_add,Complex.add_re,neg_add_rev,add_comm]
  · intro c P
    change -((A*(c • P B)).trace.re)=_
    simp only [regionalEntropyTangent,Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_neg]

-- Thin named generators keep the proof from repeatedly normalizing the
-- Gaussian functional calculus and the entire finite-time matrix product.
set_option maxHeartbeats 1500000 in
theorem exterior_regional_gaussian_production_ge_parent {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian)
    (ρ : FaithfulDensityMatrix n) :
    gaussianParentForm Q p (CFC.sqrt ρ.matrix)≤gaussianEntropyProduction hQ p ρ := by
  let L := matrixLog ρ.matrix ρ.posDef+Q
  let Y := CFC.sqrt ρ.matrix
  let A := regionalEntropyTangent L ρ.matrix
  let B := regionalEntropyTangent Y Y
  let G := regionalStateGenerator hQ p
  let H := exteriorDoubledHeatGenerator hQ p
  let T := regionalStateExp hQ p
  let S := regionalDoubleExp hQ p
  let F (t : ℝ) := A (T t)-A 1
  let E (t : ℝ) := 1+B (S t)
  have hdA : HasDerivAt F (A G) 0 :=
    (exterior_regional_entropy_tangent_deriv L ρ.matrix G).sub_const _
  have hdB : HasDerivAt E (B H) 0 :=
    (exterior_regional_entropy_tangent_deriv Y Y H).const_add _
  have ht₀ (t : ℝ) (ht : 0≤t) (M : Matrix n n ℂ) : (T t M).trace=M.trace := by
    unfold T
    rw [exterior_regional_state_eq]
    exact gaussianStateEvolution_trace hQ p hp ht M
  have hY : Y.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)).isHermitian
  have htrY : (Y*Y).trace=1 := by
    unfold Y
    rw [CFC.sqrt_mul_sqrt_self _ ρ.posDef.posSemidef.nonneg,ρ.trace_one]
  have zero_time (Z : Matrix n n ℂ→L[ℂ]Matrix n n ℂ) : (0:ℝ) • Z=0 := by
    ext X u v
    change ((0:ℝ) • Z X) u v = 0
    simp [Matrix.smul_apply]
  have h1 : E 0=0 := by
    change 1+-((Y*(NormedSpace.exp ((0:ℝ) • H)) Y).trace.re)=0
    rw [zero_time,NormedSpace.exp_zero,one_apply_eq_self,htrY,Complex.one_re,add_neg_cancel]
  have h2 : F 0=0 := by
    change A (NormedSpace.exp ((0:ℝ) • G))-A 1=0
    rw [zero_time,NormedSpace.exp_zero,sub_self]
  have hstep (t : ℝ) (ht : 0<t) : E t≤F t := by
    have hm : regionalEntropyStrip Q (T t) ρ (1/2:ℂ)=
        (((Y*S t Y).trace.re:ℝ):ℂ) := exterior_regional_gaussian_strip_midpoint hQ p hp ρ t ht.le
    have hb := exterior_regional_gaussian_strip_disk hQ p hp ρ t ht.le
    have h := regional_entropy_strip_finite_step Q (T t) (ht₀ t ht.le) ρ _ hm hb
    change 1-(Y*S t Y).trace.re≤-(((T t ρ.matrix-ρ.matrix)*L).trace.re) at h
    simp only [sub_mul,Matrix.trace_sub,Complex.sub_re] at h
    unfold E F A B regionalEntropyTangent
    rw [one_apply_eq_self,Matrix.trace_mul_comm L (T t ρ.matrix),Matrix.trace_mul_comm L ρ.matrix]
    linarith only [h]
  have hh := regional_production_ge_energy_of_finite_step F E (A G) (B H) h2 h1 hdA hdB hstep
  have he : A G=gaussianEntropyProduction hQ p ρ := by
    rw [gaussianEntropyProduction_eq]
    change -((L*gaussianGenerator hQ p ρ.matrix).trace.re)=_
    rw [Matrix.trace_mul_comm]
  have hp' : B H=gaussianParentForm Q p Y := by
    change -((Y*gaussianDoubledGenerator hQ p Y).trace.re)=_
    rw [gaussianParentForm_eq_neg_doubledGenerator hQ p hp Y,hY.eq,Matrix.mul_neg,Matrix.trace_neg,
      Complex.neg_re]
  rw [he,hp'] at hh
  exact hh

end TFIMCKG
