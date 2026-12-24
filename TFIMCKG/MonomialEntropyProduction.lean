module
public import TFIMCKG.MonomialEulerChannel
/-! Entropy production of a single monomial jump is not smaller than its
diagonal restriction.  The proof uses only complete positivity and
commutation with dephasing; it does not require this single-jump evolution to
fix the Gibbs reference. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter
open scoped Matrix BigOperators Topology Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

private def diagProject (A : Matrix n n ℂ) : Matrix n n ℂ := Matrix.diagonal (fun s => A s s)
omit [Fintype n] in
private theorem diagProject_add (A B : Matrix n n ℂ) : diagProject (A+B)=diagProject A+diagProject B := by
  simp [diagProject,Matrix.diagonal_add]
omit [Fintype n] in
private theorem diagProject_smul (c : ℝ) (A : Matrix n n ℂ) : diagProject (c • A)=c • diagProject A := by
  ext i j
  by_cases h:i=j <;> simp [diagProject,h]
private theorem diagProject_sandwich (a : n → ℂ) (A : Matrix n n ℂ) :
    diagProject (Matrix.diagonal a*A*Matrix.diagonal a) = Matrix.diagonal a*diagProject A*Matrix.diagonal a := by
  simp [diagProject,Matrix.diagonal_mul_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul]
private theorem diagProject_gain (p : n → n) (hp : Function.Involutive p) (v : n → ℂ) (A : Matrix n n ℂ) :
    diagProject (classicalMonomial p v*A*(classicalMonomial p v)ᴴ) =
      classicalMonomial p v*diagProject A*(classicalMonomial p v)ᴴ := by
  ext i j
  simp only [diagProject,classicalMonomial_gain p hp]
  by_cases h : i=j
  · subst j; simp
  · simp [h,Matrix.diagonal_apply_ne _ (hp.injective.ne h)]

theorem monoEulerState_fullPinch (p : n → n) (hp : Function.Involutive p) (v : n → ℂ)
    (ρ : FaithfulDensityMatrix n) (t : ℝ) (ht : 0≤t) :
    fullPinchDensity (monoEulerState p hp v ρ t)=monoEulerState p hp v (fullPinchDensity ρ) t := by
  apply faithfulDensity_eq_of_matrix_eq
  change diagProject (monoEulerState p hp v ρ t).matrix=(monoEulerState p hp v (fullPinchDensity ρ) t).matrix
  rw [monoEulerState_matrix p hp v _ t ht,monoEulerState_matrix p hp v _ t ht]
  change diagProject (monoEulerRaw p v t ρ.matrix)=monoEulerRaw p v t (diagProject ρ.matrix)
  simp only [monoEulerRaw,diagProject_smul,diagProject_add,monoEulerM,monoLoss,diagProject_sandwich,
    diagProject_gain p hp]

omit [Fintype n] [DecidableEq n] in
private theorem mono_right_deriv_nonpos {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt f d (Ici 0) 0) (h : ∀t, 0≤t → f t≤ f 0) : d≤0 := by
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ)∉Ioi 0 from lt_irrefl _)).mp hd.Ioi_of_Ici
  apply le_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h t (le_of_lt ht))) (sub_nonneg.mpr (le_of_lt ht))

def monoJumpDissipator (J A : Matrix n n ℂ) : Matrix n n ℂ :=
  J*A*Jᴴ-(1/2:ℂ) • ((Jᴴ*J)*A+A*(Jᴴ*J))

private theorem monoEulerVelocity_eq (p : n → n) (hp : Function.Involutive p) (v : n → ℂ) (A : Matrix n n ℂ) :
    monoEulerVelocity p v A = (2:ℝ) • monoJumpDissipator (classicalMonomial p v) A := by
  simp only [monoEulerVelocity,monoJumpDissipator,monoLoss_eq p hp,
    RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  push_cast
  module

def jumpEntropyProduction (J : Matrix n n ℂ) (ρ σ : FaithfulDensityMatrix n) : ℝ :=
  -((monoJumpDissipator J ρ.matrix*(matrixLog ρ.matrix ρ.posDef-matrixLog σ.matrix σ.posDef)).trace.re)

theorem monomial_jump_entropy_production (p : n → n) (hp : Function.Involutive p) (v : n → ℂ)
    (ρ σ : FaithfulDensityMatrix n) (s : n → ℝ) (hσ : σ.matrix=Matrix.diagonal (fun i => (s i:ℂ))) :
    jumpEntropyProduction (classicalMonomial p v) (fullPinchDensity ρ) σ ≤
    jumpEntropyProduction (classicalMonomial p v) ρ σ := by
  let P := fullPinchDensity (n:=n)
  let F (τ : FaithfulDensityMatrix n) (t : ℝ) := monoEulerState p hp v τ t
  let f (t : ℝ) := umegakiEntropy (F ρ t) σ-umegakiEntropy (F (P ρ) t) σ
  let V := monoEulerVelocity p v
  let d (τ : FaithfulDensityMatrix n) := (V τ.matrix*(matrixLog τ.matrix τ.posDef-matrixLog σ.matrix σ.posDef)).trace.re
  have h₁ (τ : FaithfulDensityMatrix n) : HasDerivWithinAt (fun t => umegakiEntropy (F τ t) σ) (d τ) (Ici 0) 0 := by
    have hd := hasDerivWithinAt_umegakiEntropy (σ:=σ) (monoEulerState_deriv p hp v τ)
    simpa only [F,d,V,matrixLog,monoEulerState_zero] using! hd
  have hd : HasDerivWithinAt f (d ρ-d (P ρ)) (Ici 0) 0 := (h₁ ρ).sub (h₁ (P ρ))
  have h := mono_right_deriv_nonpos hd (by
    intro t ht
    let G := monoEulerKraus p v t
    have he (τ : FaithfulDensityMatrix n) : (F τ t).matrix=entropyKrausOutput G τ.matrix :=
      (monoEulerState_matrix p hp v τ t ht).trans (monoEulerRaw_eq_kraus p v t ht τ.matrix)
    have hD := umegakiEntropy_kraus_dpi G (monoEuler_normalized p hp v t ht) ρ (P ρ)
      (F ρ t) (F (P ρ) t) (he _) (he _)
    have hc := fullPinch_relative_entropy_chain (F ρ t) σ s hσ
    have hP : fullPinchDensity (F ρ t)=F (P ρ) t := monoEulerState_fullPinch p hp v ρ t ht
    rw [hP] at hc
    have h₀ := fullPinch_relative_entropy_chain ρ σ s hσ
    change umegakiEntropy ρ σ=umegakiEntropy ρ (P ρ)+umegakiEntropy (P ρ) σ at h₀
    change umegakiEntropy (F ρ t) σ-umegakiEntropy (F (P ρ) t) σ ≤ umegakiEntropy (F ρ 0) σ-umegakiEntropy (F (P ρ) 0) σ
    rw [show F ρ 0=ρ from monoEulerState_zero _ _ _ _,show F (P ρ) 0=P ρ from monoEulerState_zero _ _ _ _]
    linarith)
  have he (τ : FaithfulDensityMatrix n) : d τ = -(2*jumpEntropyProduction (classicalMonomial p v) τ σ) := by
    simp only [d,V,monoEulerVelocity_eq p hp,jumpEntropyProduction,Matrix.smul_mul,Matrix.trace_smul,
      Complex.real_smul,Complex.re_ofReal_mul,mul_neg,neg_neg]
  rw [he,he] at h
  change _ ≤ jumpEntropyProduction (classicalMonomial p v) ρ σ
  dsimp only [P] at h
  linarith

end TFIMCKG

