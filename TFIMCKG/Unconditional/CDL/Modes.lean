module
public import TFIMCKG.Unconditional.CDL.Contraction
public import TFIMCKG.EntropyFlowCDLContract
public import TFIMCKG.EntropyFlowRotationCorrection
public import TFIMCKG.GaussianOperatorGain
public import TFIMCKG.ModularTanhScreen

/-! # Modes of the half log Gibbs state

The scalar frequency used in Appendix C is minus half the energy difference.
An ordered pair of eigenvectors indexes a mode even at degeneracies. -/

@[expose] public noncomputable section
namespace TFIMCKG.CDL
open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]
variable {Q X W Y : Matrix n n ℂ} {a c : ℝ}

def frequency (hQ : Q.IsHermitian) (p : n × n) : ℝ := -bohrDifference hQ p / 2

def IsMode (hQ : Q.IsHermitian) (X : Matrix n n ℂ) (a : ℝ) : Prop :=
  ∀ f, bohrMultiplier hQ f X = f (-2*a) • X

theorem entry_isMode (hQ : Q.IsHermitian) (X : Matrix n n ℂ) (p : n × n) :
    IsMode hQ (bohrEntry hQ X p.1 p.2) (frequency hQ p) := by
  intro f
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  let S := Matrix.single p.1 p.2 ((Uᴴ * X * U) p.1 p.2)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have hS : Uᴴ * (U * S * Uᴴ) * U = S := by
    calc
      _ = (Uᴴ * U) * S * (Uᴴ * U) := by simp only [mul_assoc]
      _ = _ := by simp only [hU, one_mul, mul_one]
  change U * (Matrix.of fun i j => f (hQ.eigenvalues i - hQ.eigenvalues j) *
    (Uᴴ * (U * S * Uᴴ) * U) i j) * Uᴴ = f (-2*frequency hQ p) • (U*S*Uᴴ)
  rw [hS, show -2 * frequency hQ p = bohrDifference hQ p by unfold frequency; ring,
    ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, S, Matrix.single_apply]
  split
  · next h => rw [← h.1, ← h.2]; rfl
  · simp

theorem sum_entries (hQ : Q.IsHermitian) (X : Matrix n n ℂ) :
    ∑ p : n × n, bohrEntry hQ X p.1 p.2 = X := by
  rw [Fintype.sum_prod_type]
  simpa only [bohrMultiplier_eq_sum, one_smul] using bohrMultiplier_one hQ X

variable [Nonempty n] {hQ : Q.IsHermitian}

theorem modularFilter_sum (hQ : Q.IsHermitian) (X : Matrix n n ℂ) (t : ℝ) :
    entropyModularFilter hQ X t = ∑ p : n × n,
      clockFactor (frequency hQ p) t • bohrEntry hQ X p.1 p.2 := by
  let g : ℝ → ℂ := fun u => 1 + (1/4:ℂ) * ((u:ℂ) * u)
  have hg : entropyBareFilter Q X = bohrMultiplier hQ g X := by
    unfold g
    rw [bohrMultiplier_add_filter, bohrMultiplier_one, bohrMultiplier_smul_filter,
      ← bohrMultiplier_comp, bohrMultiplier_frequency_eq_comm, bohrMultiplier_frequency_eq_comm]
    rfl
  rw [entropyModularFilter_eq, heisenbergTime_eq_bohrMultiplier hQ, hg,
    bohrMultiplier_comp, bohrMultiplier_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [g, clockFactor, frequency, bohrDifference, exteriorClockMode]
  congr 1
  push_cast
  ring_nf

theorem IsMode.left (h : IsMode hQ X a) :
    gibbsFourthRoot Q hQ * X = Complex.exp ((a:ℂ) / 2) • (X * gibbsFourthRoot Q hQ) := by
  have hh := entropyFlow_bohr_leftFourth hQ (fun _ => 1) X
  rw [bohrMultiplier_one, h, mul_one, Matrix.smul_mul, Complex.ofReal_exp] at hh
  rw [hh]
  push_cast
  ring_nf

theorem IsMode.right (h : IsMode hQ X a) :
    X * gibbsFourthRoot Q hQ = Complex.exp (-(a:ℂ) / 2) • (gibbsFourthRoot Q hQ * X) := by
  have hh := entropyFlow_bohr_rightFourth hQ (fun _ => 1) X
  rw [bohrMultiplier_one, h, mul_one, Matrix.mul_smul, Complex.ofReal_exp] at hh
  rw [hh]
  push_cast
  ring_nf

theorem IsMode.weightedComm (h : IsMode hQ X a) (Y : Matrix n n ℂ) :
    entropyWeightedComm (entropyGibbsFourthUnit Q hQ) X Y =
      Complex.exp ((a:ℂ)/2) • (X*Y) - Complex.exp (-((a:ℂ)/2)) • (Y*X) := by
  let R := entropyGibbsFourthUnit Q hQ
  have hl : (R : Matrix n n ℂ)*X = Complex.exp ((a:ℂ)/2) • (X*R.val) := h.left
  have hr : X*(R : Matrix n n ℂ) = Complex.exp (-((a:ℂ)/2)) • (R.val*X) := by
    rw [← neg_div]; exact h.right
  change entropyWeightedComm R X Y = _
  unfold entropyWeightedComm
  have h₁ : R.val * (↑R⁻¹ : Matrix n n ℂ) = 1 := R.val_inv
  have h₂ : (↑R⁻¹ : Matrix n n ℂ) * R.val = 1 := R.inv_val
  rw [hl, Matrix.smul_mul, mul_assoc X, h₁, mul_one, Matrix.smul_mul,
    mul_assoc _ X, hr, Matrix.mul_smul, ← mul_assoc, h₂, one_mul, Matrix.mul_smul]

/-- The two commutation identities needed to evaluate the differential
of the logarithm. Their joint use keeps frequency zero in the argument. -/
structure RootMode (Ω X : Matrix n n ℂ) (a : ℝ) : Prop where
  right : X * Ω = Complex.exp (-(a:ℂ)) • (Ω*X)
  logComm : cfc Real.log (Ω*Ω)*X - X*cfc Real.log (Ω*Ω) = (2*(a:ℂ)) • X

theorem IsMode.root (h : IsMode hQ X a) :
    RootMode (gibbsSqrt Q hQ) X a := by
  constructor
  · rw [← gibbsFourthRoot_mul_self, ← mul_assoc, h.right, Matrix.smul_mul, mul_assoc, h.right,
      Matrix.mul_smul, smul_smul, ← Complex.exp_add, ← mul_assoc,
      show -(a:ℂ)/2 + -(a:ℂ)/2 = -a by ring]
  · have hlog := matrixLog_gibbsState Q hQ
    unfold matrixLog at hlog
    rw [gibbsSqrt_mul_self, hlog,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      Matrix.neg_mul, Matrix.mul_neg]
    have hc : Q*X-X*Q = ((-2*a:ℝ):ℂ) • X := (bohrMultiplier_frequency_eq_comm hQ X).symm.trans (h _)
    calc
      _ = -(Q*X-X*Q) := by abel
      _ = _ := by rw [hc, ← neg_smul]; push_cast; simp

omit [Nonempty n] in
theorem RootMode.mul {Ω : Matrix n n ℂ} (h : RootMode Ω X a) (g : RootMode Ω W c) :
    RootMode Ω (X*W) (a+c) := by
  constructor
  · rw [mul_assoc, g.right, Matrix.mul_smul, ← mul_assoc, h.right, Matrix.smul_mul,
      smul_smul, ← Complex.exp_add, Complex.ofReal_add, mul_assoc, neg_add_rev]
  · let L := cfc Real.log (Ω*Ω)
    change L*(X*W) - X*W*L = _
    calc
      _ = (L*X-X*L)*W + X*(L*W-W*L) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, mul_assoc]; abel
      _ = _ := by
        unfold L
        rw [h.logComm, g.logComm, Matrix.smul_mul, Matrix.mul_smul, ← add_smul,
          Complex.ofReal_add, mul_add]

end TFIMCKG.CDL
