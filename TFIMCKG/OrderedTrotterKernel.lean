module

public import TFIMCKG.OrderedEdwardsSokal
public import TFIMCKG.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic.NoncommRing

/-! Exact commuting transverse Pauli transfer of a finite Lie–Trotter step.
No cyclic matrix-power expansion or continuum limit is asserted here. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped BigOperators Matrix Matrix.Norms.Operator

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

omit [Fintype ι] in
private theorem flip_commute (x y : ι) (s : SpinConfig ι) :
    flip x (flip y s) = flip y (flip x s) := by
  by_cases h : x = y
  · subst y
    rfl
  · funext i
    by_cases hx : i = x
    · subst i
      simp [flip_apply_ne h]
    · by_cases hy : i = y
      · subst i
        simp [flip_apply_ne hx]
      · simp [flip_apply_ne hx, flip_apply_ne hy]

/-- Multiplication on the right by a Pauli X permutes exactly one column bit. -/
theorem mul_pauliX_apply (A : Matrix (SpinConfig ι) (SpinConfig ι) ℂ)
    (x : ι) (r s : SpinConfig ι) : (A * pauliX x) r s = A r (flip x s) := by
  classical
  simp [Matrix.mul_apply, pauliX, mul_ite]

/-- Multiplication on the left by a Pauli X permutes exactly one row bit. -/
theorem pauliX_mul_apply (A : Matrix (SpinConfig ι) (SpinConfig ι) ℂ)
    (x : ι) (r s : SpinConfig ι) : (pauliX x * A) r s = A (flip x r) s := by
  classical
  have h (z : SpinConfig ι) : r = flip x z ↔ flip x r = z := by
    constructor
    · intro e
      simp [e]
    · intro e
      rw [← e, flip_flip]
  simp [Matrix.mul_apply, pauliX, h, ite_mul, eq_comm]

/-- Each single-site transverse Pauli proposal is an involution. -/
theorem pauliX_sq (x : ι) : (pauliX x)^2 = 1 := by
  ext r s
  rw [pow_two, mul_pauliX_apply]
  simp [pauliX, Matrix.one_apply]

/-- Transverse Pauli proposals commute even when their sites coincide. -/
theorem pauliX_commute (x y : ι) : Commute (pauliX x) (pauliX y) := by
  apply Matrix.ext
  intro r s
  rw [mul_pauliX_apply, mul_pauliX_apply]
  simp only [pauliX, flip_commute x y]

private theorem matrixExp_mul_of_eigen {n : Type*} [Fintype n] [DecidableEq n]
    (M P : Matrix n n ℂ) (z : ℂ) (h : M * P = z • P) :
    NormedSpace.exp M * P = Complex.exp z • P := by
  have hp (k : ℕ) : M ^ k * P = z ^ k • P := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, Matrix.mul_smul, h, smul_smul, pow_succ]
  let C := (LinearMap.mulRight ℂ P).toContinuousLinearMap
  change C (NormedSpace.exp M) = _
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) M,
    C.map_tsum (NormedSpace.expSeries_summable' M)]
  simp only [show ∀ X : Matrix n n ℂ, C X = X * P from fun _ => rfl,
    Matrix.smul_mul, hp, smul_smul]
  let sc := ContinuousLinearMap.toSpanSingleton ℂ P
  change (∑' k : ℕ, sc ((k.factorial : ℂ)⁻¹ • z ^ k)) = _
  rw [← sc.map_tsum (NormedSpace.expSeries_summable' z),
    ← congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) z, Complex.exp_eq_exp_ℂ]
  rfl

/-- The literal matrix exponential of one transverse Pauli flip, with
ordinary real hyperbolic factors. -/
theorem pauliX_exp_smul (x : ι) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • pauliX x) =
      (Real.cosh t : ℂ) • (1 : Matrix (SpinConfig ι) (SpinConfig ι) ℂ) +
        (Real.sinh t : ℂ) • pauliX x := by
  let X := pauliX x
  let M := (t : ℂ) • X
  have hsq : X * X = 1 := by simpa only [pow_two, X] using pauliX_sq x
  have hp : M * (1 + X) = (t : ℂ) • (1 + X) := by
    change ((t : ℂ) • X) * (1 + X) = _
    rw [Matrix.smul_mul, mul_add, mul_one, hsq, add_comm X]
  have hn : M * (1 - X) = (-(t : ℂ)) • (1 - X) := by
    change ((t : ℂ) • X) * (1 - X) = _
    rw [Matrix.smul_mul, mul_sub, mul_one, hsq, neg_smul, ← smul_neg, neg_sub]
  have he :=
    congrArg (fun P : Matrix (SpinConfig ι) (SpinConfig ι) ℂ => (1 / 2 : ℂ) • P)
      (congrArg₂ (· + ·) (matrixExp_mul_of_eigen M _ _ hp) (matrixExp_mul_of_eigen M _ _ hn))
  change (1 / 2 : ℂ) • (NormedSpace.exp M * (1 + X) +
    NormedSpace.exp M * (1 - X)) =
    (1 / 2 : ℂ) • (Complex.exp (t : ℂ) • (1 + X) +
      Complex.exp (-(t : ℂ)) • (1 - X)) at he
  rw [← mul_add, show (1 + X : Matrix (SpinConfig ι) (SpinConfig ι) ℂ) + (1 - X) =
      (2 : ℂ) • (1 : Matrix (SpinConfig ι) (SpinConfig ι) ℂ) by
        rw [two_smul]; abel,
    Matrix.mul_smul, mul_one, smul_smul,
    show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at he
  change NormedSpace.exp M = _
  rw [he, Real.cosh_eq, Real.sinh_eq, Complex.ofReal_div, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg]
  simp only [smul_add, smul_sub, smul_smul]
  module

/-- Single-site spin transfer factor in the longitudinal basis. -/
def transverseKernelFactor (t : ℝ) (a b : Bool) : ℝ :=
  if a = b then Real.cosh t else Real.sinh t

/-- Transfer kernel restricted to a finite subset of spins, calculated
directly from the exact Pauli matrix exponential. -/
theorem transverseExp_partial_apply (S : Finset ι) (t : ℝ) (r s : SpinConfig ι) :
    (NormedSpace.exp (∑ x ∈ S, (t : ℂ) • pauliX x)) r s =
      if ∀ x ∉ S, r x = s x then
        ((∏ x ∈ S, transverseKernelFactor t (r x) (s x) : ℝ) : ℂ) else 0 := by
  classical
  induction S using Finset.induction_on generalizing r with
  | empty =>
    by_cases h : r = s
    · subst r
      simp
    · have h' : ¬ ∀ x, r x = s x := fun h' => h (funext h')
      simp [h, h']
  | @insert a S ha ih =>
    have hh : Commute ((t : ℂ) • pauliX a)
          (∑ x ∈ S, (t : ℂ) • pauliX x) := by
      apply Commute.sum_right
      intro x _
      exact ((pauliX_commute a x).smul_left t).smul_right t
    rw [Finset.sum_insert ha, Matrix.exp_add_of_commute _ _ hh, pauliX_exp_smul,
      add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, pauliX_mul_apply]
    rw [ih r, ih (flip a r)]
    have hp : (∏ x ∈ S, transverseKernelFactor t (flip a r x) (s x)) =
        ∏ x ∈ S, transverseKernelFactor t (r x) (s x) := by
      apply Finset.prod_congr rfl
      intro x hx
      have hn : x ≠ a := fun h => ha (h ▸ hx)
      rw [flip_apply_ne hn]
    rw [hp, Finset.prod_insert ha]
    by_cases hc : ∀ x ∉ insert a S, r x = s x
    · have h₁ : (∀ x ∉ S, r x = s x) ↔ r a = s a := by
        constructor
        · exact fun h => h a ha
        · intro h x hx
          by_cases hxa : x = a
          · simpa [hxa] using h
          · exact hc x (by simp [hxa, hx])
      have h₂ : (∀ x ∉ S, flip a r x = s x) ↔ r a ≠ s a := by
        constructor
        · intro h he
          have hh' := h a ha
          rw [flip_apply_same, he] at hh'
          cases hs : s a <;> simp [hs] at hh'
        · intro h x hx
          by_cases hxa : x = a
          · subst x
            rw [flip_apply_same]
            cases hr : r a <;> cases hs : s a
            · exact False.elim (h (hr.trans hs.symm))
            · simp
            · simp
            · exact False.elim (h (hr.trans hs.symm))
          · rw [flip_apply_ne hxa]
            exact hc x (by simp [hxa, hx])
      rw [ite_eq_left hc]
      by_cases h : r a = s a
      · rw [ite_eq_left (h₁.mpr h), ite_eq_right (fun h' => (h₂.mp h') h)]
        simp [transverseKernelFactor, h, Complex.ofReal_mul, smul_eq_mul]
      · rw [ite_eq_right (fun h' => h (h₁.mp h')), ite_eq_left (h₂.mpr h)]
        simp [transverseKernelFactor, h, Complex.ofReal_mul, smul_eq_mul]
    · have h₁ : ¬ ∀ x ∉ S, r x = s x :=
        fun h => hc (fun x hx => h x (fun hn => hx (Finset.mem_insert_of_mem hn)))
      have h₂ : ¬ ∀ x ∉ S, flip a r x = s x := by
        intro h
        apply hc
        intro x hx
        have hxa : x ≠ a := fun e => hx (e ▸ Finset.mem_insert_self _ _)
        have hs := h x (fun hn => hx (Finset.mem_insert_of_mem hn))
        rw [flip_apply_ne hxa] at hs
        exact hs
      rw [ite_eq_right hc, ite_eq_right h₁, ite_eq_right h₂]
      simp

/-- The literal transverse transfer on all sites factors into the single
time-slice kernel at each site. -/
theorem transverseExp_apply (t : ℝ) (r s : SpinConfig ι) :
    (NormedSpace.exp ((t : ℂ) • ∑ x : ι, pauliX x)) r s =
      ((∏ x : ι, transverseKernelFactor t (r x) (s x) : ℝ) : ℂ) := by
  classical
  rw [Finset.smul_sum, transverseExp_partial_apply]
  simp


/-- The imaginary-time Ising bond strength for a positive single-spin time
step. In the finite FK model it is defined from the same hyperbolic ratio. -/
def trotterTemporalIsing (t : ℝ) : ℝ := -(Real.log (Real.tanh t)) / 2

/-- Common positive off-spin-independent transfer normalization per site. -/
def trotterTemporalPrefactor (t : ℝ) : ℝ :=
  Real.cosh t * Real.exp (-trotterTemporalIsing t)

theorem trotterTemporalPrefactor_pos (t : ℝ) : 0 < trotterTemporalPrefactor t :=
  mul_pos (Real.cosh_pos t) (Real.exp_pos _)

private theorem tanh_pos_of_step {t : ℝ} (ht : 0 < t) : 0 < Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  have hex := Real.exp_lt_exp.mpr (show -t < t by linarith)
  exact div_pos (div_pos (sub_pos.mpr hex) (by norm_num)) (Real.cosh_pos _)

/-- Exact Ising edge weight for a single-site temporal matrix entry. Both
equal and unequal endpoint spin values use the same scalar prefactor. -/
theorem transverseKernelFactor_eq_ising (t : ℝ) (ht : 0 < t) (a b : Bool) :
    transverseKernelFactor t a b =
      trotterTemporalPrefactor t * Real.exp (trotterTemporalIsing t * spin a * spin b) := by
  let J := trotterTemporalIsing t
  have hc : Real.cosh t * Real.exp (-2 * J) = Real.sinh t := by
    have he : -2 * J = Real.log (Real.tanh t) := by
      unfold J trotterTemporalIsing
      ring
    rw [he, Real.exp_log (tanh_pos_of_step ht), Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos t).ne']
  change transverseKernelFactor t a b = (Real.cosh t * Real.exp (-J)) *
    Real.exp (J * spin a * spin b)
  have hp : (Real.cosh t * Real.exp (-J)) * Real.exp J = Real.cosh t := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hm : (Real.cosh t * Real.exp (-J)) * Real.exp (-J) = Real.sinh t := by
    rw [mul_assoc, ← Real.exp_add, show -J + -J = -2 * J by ring, hc]
  cases a <;> cases b
  · simpa [transverseKernelFactor, spin] using hp.symm
  · simpa [transverseKernelFactor, spin] using hm.symm
  · simpa [transverseKernelFactor, spin] using hm.symm
  · simpa [transverseKernelFactor, spin] using hp.symm

/-- One actual finite Lie–Trotter step of the normalized TFIM inverse
temperature interval, in the longitudinal spin matrix basis. -/
def tfimTrotterTransfer (L M : ℕ) (b : Boundary) (K g : ℝ) :
    Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
  NormedSpace.exp (Matrix.diagonal (fun r =>
    (((K / ((M + 1 : ℕ) : ℝ)) * bondSum b r : ℝ) : ℂ))) *
  NormedSpace.exp (((g / ((M + 1 : ℕ) : ℝ) : ℝ) : ℂ) • ∑ x : Site L, pauliX x)

/-- The exact single step has the Ising spatial contribution at its first
slice and a product of physical temporal factors. The common normalization
is independent of the endpoints and thus cancels in all normalized path sums. -/
theorem tfimTrotterTransfer_apply (L M : ℕ) (b : Boundary) (K g : ℝ) (hg : 0 < g)
    (r s : SpinConfig (Site L)) :
    let t := g / ((M + 1 : ℕ) : ℝ)
    tfimTrotterTransfer L M b K g r s =
      (((trotterTemporalPrefactor t) ^ Fintype.card (Site L) *
        (Real.exp ((K / ((M + 1 : ℕ) : ℝ)) * bondSum b r) *
          ∏ x : Site L, Real.exp (trotterTemporalIsing t * spin (r x) * spin (s x))) : ℝ) : ℂ) := by
  classical
  dsimp only
  unfold tfimTrotterTransfer
  rw [Matrix.exp_diagonal, Matrix.diagonal_mul, transverseExp_apply, Pi.exp_def]
  change NormedSpace.exp ((((K / ((M + 1 : ℕ) : ℝ)) * bondSum b r : ℝ)) : ℂ) *
      ((∏ x : Site L, transverseKernelFactor (g / ((M + 1 : ℕ) : ℝ)) (r x) (s x) : ℝ) : ℂ) = _
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1
  have ht : 0 < g / ((M + 1 : ℕ) : ℝ) := div_pos hg (by positivity)
  simp_rw [transverseKernelFactor_eq_ising _ ht]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  ring

end TFIMCKG
