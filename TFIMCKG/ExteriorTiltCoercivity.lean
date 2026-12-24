module
public import TFIMCKG.RegionalCompressedAbsorption

/-! Dual approach to the faithful projection in Proposition 4.6.
The tilted log partition plus a prescribed expectation is coercive on
every real space of traceless Hermitian perturbations. The proof uses
an explicit faithful competitor, not a singular entropy derivative. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def exteriorTiltObjective (ρ : FaithfulDensityMatrix n) (Q V : Matrix n n ℂ) : ℝ :=
  Real.log (partitionFunction (Q+V))+(ρ.matrix*V).trace.re

theorem exteriorTiltObjective_lower (ρ τ : FaithfulDensityMatrix n) {Q V : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (hV : V.IsHermitian) :
    Real.log (partitionFunction Q)-umegakiEntropy τ (gibbsDensity Q hQ)+((ρ.matrix-τ.matrix)*V).trace.re ≤
      exteriorTiltObjective ρ Q V := by
  have h := umegakiEntropy_nonneg τ (gibbsDensity (Q+V) (hQ.add hV))
  rw [umegakiEntropy_gibbsDensity] at h ⊢
  simp only [mul_add,Matrix.trace_add,Complex.add_re,sub_mul,Matrix.trace_sub,Complex.sub_re,exteriorTiltObjective] at *
  linarith

theorem exteriorTiltObjective_coercive (ρ : FaithfulDensityMatrix n) {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) :
    ∃δ : ℝ,0<δ ∧ ∀V : Matrix n n ℂ,V.IsHermitian → V.trace=0 →
      Real.log (partitionFunction Q)-(Real.log (Fintype.card n:ℝ)+2*‖Q‖)+δ*(‖V‖-1)≤exteriorTiltObjective ρ Q V := by
  obtain ⟨b,hb,hbρ⟩ := (CFC.exists_pos_algebraMap_le_iff ρ.matrix ρ.posDef.isHermitian).2
    (fun _ hx=>ρ.posDef.isStrictlyPositive.spectrum_pos hx)
  rw [Algebra.algebraMap_eq_smul_one] at hbρ
  let δ := b/2
  have hδ : 0<δ := half_pos hb
  refine ⟨δ,hδ,?_⟩
  intro V hV htr
  let a := δ/(1+‖V‖)
  have hn : 0<1+‖V‖ := by positivity
  have ha : 0≤a := (div_pos hδ hn).le
  have hv : V≤‖V‖ • (1: Matrix n n ℂ) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using IsSelfAdjoint.le_algebraMap_norm_self V hV
  have hav : a*‖V‖≤δ := by
    dsimp only [a];rw [div_mul_eq_mul_div,div_le_iff₀ hn]; nlinarith
  have hbound : a • V≤δ • (1:Matrix n n ℂ) :=
    (smul_le_smul_of_nonneg_left hv ha).trans (by rw [smul_smul];exact smul_le_smul_of_nonneg_right hav zero_le_one)
  have hs : δ • (1:Matrix n n ℂ)≤ρ.matrix-a • V := by
    rw [le_sub_iff_add_le]
    apply (add_le_add_right hbound _).trans
    rw [←add_smul,show δ+δ=b by dsimp only [δ];ring];exact hbρ
  let τ : FaithfulDensityMatrix n := {
    matrix := ρ.matrix-a • V
    posDef := by
      have hpd : (δ • (1:Matrix n n ℂ)).PosDef := Matrix.PosDef.one.smul hδ
      exact Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.of_le hpd.isStrictlyPositive hs)
    trace_one := by rw [Matrix.trace_sub,Matrix.trace_smul,htr,smul_zero,sub_zero,ρ.trace_one] }
  have hh : ‖V‖^2≤(V*V).trace.re := by
    calc _ ≤ ‖gaussianVectorizeEquiv n V‖^2 := pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_gaussianVectorize V) 2
         _ = _ := by rw [gaussianVectorize_norm_sq,←Complex.ofReal_re (gaussianHSNormSq V),←trace_conjTranspose_mul_eq_gaussianHSNormSq,hV.eq]
  have hτ : ((ρ.matrix-τ.matrix)*V).trace.re=a*(V*V).trace.re := by
    change ((ρ.matrix-(ρ.matrix-a • V))*V).trace.re=_
    rw [sub_sub_cancel,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  have hscalar : δ*(‖V‖-1)≤a*‖V‖^2 := by
    rw [show a*‖V‖^2 = (δ*‖V‖^2)/(1+‖V‖) by dsimp only [a];ring,le_div_iff₀ hn];nlinarith
  have hcost := umegakiEntropy_gibbsDensity_le_log_card_add_two_norm τ Q hQ
  have htilt := exteriorTiltObjective_lower ρ τ hQ hV
  rw [hτ] at htilt
  linarith only [hcost,htilt,hscalar.trans (mul_le_mul_of_nonneg_left hh ha)]

end TFIMCKG
