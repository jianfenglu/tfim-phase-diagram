module
public import TFIMCKG.ExteriorGibbsSourceDerivative
public import TFIMCKG.RegionalWeightedCTail
/-! Finite algebra for the exact odd-Bohr rotation appearing in (5.5).
No norm or locality premise about this multiplier is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The zero-frequency value is the removable value. This remains the
literal correction even in degenerate eigenspaces. -/
def entropyFlowRotationFilter (x : ℝ) : ℝ :=
  if x=0 then 0 else 1/(4*Real.sinh (x/4))-1/x

theorem entropyFlowRotationFilter_odd (x : ℝ) :
    entropyFlowRotationFilter (-x)= -entropyFlowRotationFilter x := by
  by_cases hx : x=0
  · subst x; simp [entropyFlowRotationFilter]
  · simp only [entropyFlowRotationFilter,neg_eq_zero,ite_eq_right hx,neg_div,Real.sinh_neg]
    rw [mul_neg,div_neg,div_neg]
    ring

def entropyFlowRotation {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  bohrMultiplier hQ (fun x=>(entropyFlowRotationFilter x:ℂ)) X

omit [Nonempty n] in
theorem entropyFlowRotation_skew {Q X : Matrix n n ℂ} (hQ : Q.IsHermitian) (hX : X.IsHermitian) :
    (entropyFlowRotation hQ X)ᴴ = -entropyFlowRotation hQ X := by
  unfold entropyFlowRotation
  rw [bohrMultiplier_conjTranspose,hX.eq]
  have h : (fun x : ℝ=>star ((entropyFlowRotationFilter (-x):ℝ):ℂ)) =
      fun x=>(-1:ℂ)*((entropyFlowRotationFilter x:ℝ):ℂ) := by
    funext x
    rw [entropyFlowRotationFilter_odd,Complex.ofReal_neg,Complex.star_def,
      map_neg,Complex.conj_ofReal,neg_one_mul]
  rw [h,bohrMultiplier_smul_filter,neg_one_smul]

private theorem entropyFlowRotation_scalar (x : ℝ) :
    (-1/4:ℝ)*(Real.exp (x/4)+Real.exp (-(x/4)))*gibbsSourceScalar x =
      -1/2+(Real.exp (x/4)-Real.exp (-(x/4)))*entropyFlowRotationFilter x := by
  by_cases hx : x=0
  · subst x; norm_num [entropyFlowRotationFilter,gibbsSourceScalar]
  · have hs : Real.sinh (x/4)≠0 := by
      intro h
      apply hx
      have hh : x/4=0 := Real.sinh_injective (h.trans Real.sinh_zero.symm)
      linarith
    have hc := (Real.cosh_pos (x/4)).ne'
    have h₁ : Real.exp (x/4)+Real.exp (-(x/4))=2*Real.cosh (x/4) := by
      rw [Real.cosh_eq]; ring
    have h₂ : Real.exp (x/4)-Real.exp (-(x/4))=2*Real.sinh (x/4) := by
      rw [Real.sinh_eq]; ring
    rw [h₁,h₂,entropyFlowRotationFilter,ite_eq_right hx,gibbsSourceScalar,ite_eq_right hx,
      Real.tanh_eq_sinh_div_cosh]
    field_simp [hx,hs,hc]
    ring

private theorem entropyFlow_fourth_exp {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) :
    gibbsFourthRoot Q hQ = (Real.sqrt (Real.sqrt (partitionFunction Q)))⁻¹ •
      exp ((↑(-(1/4 : ℝ)) : ℂ) • Q) := by
  unfold gibbsFourthRoot gibbsWeight
  rw [←neg_smul]
  rfl

omit [Nonempty n] in
private theorem entropyFlow_exp_inverse (Q : Matrix n n ℂ) (v : ℝ) :
    exp ((v:ℂ)•Q)*exp ((↑(-v):ℂ)•Q)=1 := by
  rw [Complex.ofReal_neg,neg_smul]
  let E := (v:ℂ)•Q
  change exp E*exp (-E)=1
  rw [←Matrix.exp_add_of_commute _ _ (Commute.refl E).neg_right,add_neg_cancel,NormedSpace.exp_zero]

/-- Move a right fourth root through an observable. The physical conjugation
costs the Bohr scalar exp(ω/4), not an operator-norm condition number. -/
theorem entropyFlow_bohr_rightFourth {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (f : ℝ→ℂ) (X : Matrix n n ℂ) :
    bohrMultiplier hQ f X*gibbsFourthRoot Q hQ =
      gibbsFourthRoot Q hQ*bohrMultiplier hQ (fun x=>(Real.exp (x/4):ℂ)*f x) X := by
  have h := exp_mul_bohrMultiplier_mul_exp hQ (1/4:ℝ) f X
  simp_rw [show ∀ x : ℝ, (1/4:ℝ)*x=x/4 from fun x=>by ring] at h
  have hI := entropyFlow_exp_inverse Q (-(1/4:ℝ))
  simp only [neg_neg] at hI
  rw [entropyFlow_fourth_exp,Matrix.mul_smul,Matrix.smul_mul,←h,←mul_assoc,←mul_assoc,hI,one_mul]

/-- Opposite modular direction for the other root. -/
theorem entropyFlow_bohr_leftFourth {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (f : ℝ→ℂ) (X : Matrix n n ℂ) :
    gibbsFourthRoot Q hQ*bohrMultiplier hQ f X =
      bohrMultiplier hQ (fun x=>(Real.exp (-(x/4)):ℂ)*f x) X*gibbsFourthRoot Q hQ := by
  have h := exp_mul_bohrMultiplier_mul_exp hQ (-(1/4:ℝ)) f X
  simp_rw [show ∀ x : ℝ, (-(1/4:ℝ))*x= -(x/4) from fun x=>by ring] at h
  simp only [neg_neg] at h
  rw [entropyFlow_fourth_exp,Matrix.smul_mul,Matrix.mul_smul,←h,mul_assoc _ (exp _) (exp _),
    entropyFlow_exp_inverse Q (1/4:ℝ),mul_one]

set_option maxHeartbeats 900000 in
/-- The exact noncommuting part of the Gibbs root derivative after
subtracting the physical centered sandwich. The trace center is
carried explicitly and cancels no trial-state term. -/
theorem entropyFlow_rotation_corrects_QBP {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (X : Matrix n n ℂ) (c : ℝ) :
    let Ω := gibbsSqrt Q hQ
    let R := gibbsFourthRoot Q hQ
    let B := gibbsSourceScreen Q X
    let W := entropyFlowRotation hQ X
    (-1/4:ℝ) • (B*Ω+Ω*B)+(c/2) • Ω =
      (-1/2:ℝ) • (R*(X-(c:ℂ)•(1:Matrix n n ℂ))*R)+(W*Ω-Ω*W) := by
  intro Ω R B W
  have hΩ : Ω=R*R := (gibbsFourthRoot_mul_self Q hQ).symm
  let f (x : ℝ) : ℂ := (gibbsSourceScalar x:ℂ)
  let w (x : ℝ) : ℂ := (entropyFlowRotationFilter x:ℂ)
  let F (h : ℝ→ℂ) := bohrMultiplier hQ h X
  let plus (h : ℝ→ℂ) (x : ℝ) := (Real.exp (x/4):ℂ)*h x
  let minus (h : ℝ→ℂ) (x : ℝ) := (Real.exp (-(x/4)):ℂ)*h x
  have hB : B=F f := gibbsSourceScreen_eq_bohr hQ X
  have hW : W=F w := rfl
  have hplus (h : ℝ→ℂ) : F h*Ω=R*F (plus h)*R := by
    rw [hΩ,←mul_assoc,entropyFlow_bohr_rightFourth hQ h X]
  have hminus (h : ℝ→ℂ) : Ω*F h=R*F (minus h)*R := by
    rw [hΩ,mul_assoc,entropyFlow_bohr_leftFourth hQ h X,←mul_assoc]
  have hScalar : (-1/4:ℝ) • (F (plus f)+F (minus f)) =
      (-1/2:ℝ) • X+(F (plus w)-F (minus w)) := by
    unfold F
    rw [←bohrMultiplier_add_filter hQ,real_smul_bohrMultiplier,
      ←bohrMultiplier_sub_filter hQ]
    conv_rhs =>
      lhs
      rw [←bohrMultiplier_one hQ X,real_smul_bohrMultiplier]
    rw [←bohrMultiplier_add_filter hQ]
    congr 1
    funext x
    dsimp [f,w,plus,minus]
    have h := congrArg Complex.ofReal (entropyFlowRotation_scalar x)
    simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub] at h
    linear_combination h
  have hA : (-1/4:ℝ) • (R*F (plus f)*R+R*F (minus f)*R) =
      (-1/2:ℝ) • (R*X*R)+(R*F (plus w)*R-R*F (minus w)*R) := by
    have hh := congrArg (fun Z : Matrix n n ℂ=>R*Z*R) hScalar
    simpa only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul] using hh
  rw [hB,hW,hplus,hminus,hplus,hminus,hA,hΩ]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    ←Complex.coe_smul]
  module

end TFIMCKG
