module
public import TFIMCKG.QuantumEntropyVariational
public import TFIMCKG.EntropyTransport

/-! Umegaki data processing for normalized finite Kraus channels acting on
faithful pairs in the original physical matrix algebra. The proof integrates a
two-sided resolvent: pull back the variational test through the Heisenberg
channel, and pay both quadratic terms by its exact Schwarz remainder. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set MeasureTheory
open scoped Matrix BigOperators ComplexOrder Interval
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

def entropyMatrixExpect (ρ T : Matrix n n ℂ) : ℝ := (ρ*T).trace.re

def entropyKrausOutput (Γ : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i, Γ i * ρ * (Γ i)ᴴ

omit [DecidableEq n] in
theorem entropyKraus_trace_dual (Γ : ι → Matrix n n ℂ) (ρ T : Matrix n n ℂ) :
    entropyMatrixExpect (entropyKrausOutput Γ ρ) T = entropyMatrixExpect ρ (entropyKrausChannel Γ T) := by
  simp only [entropyMatrixExpect,entropyKrausOutput,entropyKrausChannel,Finset.sum_mul,Finset.mul_sum,
    Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc (Γ i*ρ),mul_assoc (Γ i),Matrix.trace_mul_comm (Γ i)]
  simp only [mul_assoc]

omit [DecidableEq n] in
theorem entropyKraus_star (Γ : ι → Matrix n n ℂ) (T : Matrix n n ℂ) :
    entropyKrausChannel Γ Tᴴ = (entropyKrausChannel Γ T)ᴴ := by
  simp only [entropyKrausChannel,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,mul_assoc]

theorem entropyKraus_schwarz (Γ : ι → Matrix n n ℂ) (hu : ∑ i, (Γ i)ᴴ*Γ i=1) (T : Matrix n n ℂ) :
    let S := entropyKrausChannel Γ T
    entropyKrausChannel Γ (Tᴴ*T) - Sᴴ*S = ∑ i, (T*Γ i-Γ i*S)ᴴ*(T*Γ i-Γ i*S) := by
  let S := entropyKrausChannel Γ T
  change entropyKrausChannel Γ (Tᴴ*T) - Sᴴ*S = _
  have hterm (G : Matrix n n ℂ) :
      (T*G-G*S)ᴴ*(T*G-G*S) = Gᴴ*(Tᴴ*T)*G - (Gᴴ*Tᴴ*G)*S - Sᴴ*(Gᴴ*T*G) + Sᴴ*(Gᴴ*G)*S := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
    noncomm_ring
  change _ = ∑ i, (T*Γ i-Γ i*S)ᴴ*(T*Γ i-Γ i*S)
  simp_rw [hterm]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,
    ←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,hu,mul_one]
  change _ = entropyKrausChannel Γ (Tᴴ*T)-entropyKrausChannel Γ Tᴴ*S-Sᴴ*S+Sᴴ*S
  rw [entropyKraus_star]
  change _ = _ - Sᴴ*S-Sᴴ*S+Sᴴ*S
  abel

theorem entropyTest_schwarz (Γ : ι → Matrix n n ℂ) (hu : ∑ i, (Γ i)ᴴ*Γ i=1)
    (ρ : FaithfulDensityMatrix n) (T : Matrix n n ℂ) :
    entropyMatrixExpect ρ.matrix ((entropyKrausChannel Γ T)ᴴ*entropyKrausChannel Γ T) ≤
      entropyMatrixExpect ρ.matrix (entropyKrausChannel Γ (Tᴴ*T)) := by
  have hp (G : Matrix n n ℂ) : 0≤ (ρ.matrix*(Gᴴ*G)).trace.re := by
    rw [←mul_assoc, Matrix.trace_mul_cycle]
    have h := (Complex.nonneg_iff.mp (ρ.posDef.posSemidef.conjTranspose_mul_mul_same Gᴴ).trace_nonneg).1
    simpa only [Matrix.conjTranspose_conjTranspose] using h
  apply sub_nonneg.mp
  unfold entropyMatrixExpect
  rw [←Complex.sub_re,←Matrix.trace_sub,←mul_sub,entropyKraus_schwarz Γ hu,
    Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]
  exact Finset.sum_nonneg (fun i _ => hp _)

omit [DecidableEq n] in
private theorem entropyMatrixTest_expanded (ρ σ T : Matrix n n ℂ) (u : ℝ) :
    entropyMatrixTest ρ σ u T =
    2*(entropyMatrixExpect ρ Tᴴ - entropyMatrixExpect σ Tᴴ) -
    (u*entropyMatrixExpect ρ (T*Tᴴ)+(1-u)*entropyMatrixExpect σ (Tᴴ*T)) := by
  unfold entropyMatrixTest entropyMatrixExpect
  rw [mul_sub,Matrix.trace_sub, Complex.sub_re,Matrix.trace_mul_comm Tᴴ ρ,
    Matrix.trace_mul_comm Tᴴ σ,mul_add,Matrix.trace_add,Complex.add_re,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.trace_smul,Matrix.trace_smul,Complex.real_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,Matrix.trace_mul_comm Tᴴ (ρ*T),
    mul_assoc ρ T,←mul_assoc Tᴴ T σ,Matrix.trace_mul_comm (Tᴴ*T) σ]

theorem entropyMatrixTest_kraus_le (Γ : ι → Matrix n n ℂ) (hΓ : ∑ i, (Γ i)ᴴ*Γ i=1)
    (ρ σ : FaithfulDensityMatrix n) {u : ℝ} (hu : u ∈ Icc 0 1) (T : Matrix n n ℂ) :
    entropyMatrixTest (entropyKrausOutput Γ ρ.matrix) (entropyKrausOutput Γ σ.matrix) u T ≤
      entropyMatrixTest ρ.matrix σ.matrix u (entropyKrausChannel Γ T) := by
  rw [entropyMatrixTest_expanded,entropyMatrixTest_expanded]
  simp only [entropyKraus_trace_dual,entropyKraus_star]
  have hL := entropyTest_schwarz Γ hΓ ρ Tᴴ
  rw [Matrix.conjTranspose_conjTranspose,entropyKraus_star,Matrix.conjTranspose_conjTranspose] at hL
  have hR := entropyTest_schwarz Γ hΓ σ T
  linarith [mul_le_mul_of_nonneg_left hL hu.1,mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hu.2)]

theorem umegakiEntropy_kraus_dpi (Γ : ι → Matrix n n ℂ) (hΓ : ∑ i, (Γ i)ᴴ*Γ i=1)
    (ρ σ ρ' σ' : FaithfulDensityMatrix n)
    (hρ : ρ'.matrix = entropyKrausOutput Γ ρ.matrix)
    (hσ : σ'.matrix = entropyKrausOutput Γ σ.matrix) :
    umegakiEntropy ρ' σ' ≤ umegakiEntropy ρ σ := by
  rw [umegakiEntropy_as_resolvent,umegakiEntropy_as_resolvent]
  have hi (a b : FaithfulDensityMatrix n) :
      IntervalIntegrable (fun u : ℝ => (1-u)*quantumEntropyResolvent a b u) volume 0 1 :=
    (ContinuousOn.mul (show ContinuousOn (fun u : ℝ => 1-u) (uIcc 0 1) by fun_prop)
      (quantumEntropyResolvent_continuousOn a b)).intervalIntegrable
  apply intervalIntegral.integral_mono_on zero_le_one (hi _ _) (hi _ _)
  intro u hu
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu.2)
  obtain ⟨T,hT⟩ := (quantumEntropyResolvent_isGreatest ρ' σ' hu).1
  rw [←hT,hρ,hσ]
  exact (entropyMatrixTest_kraus_le Γ hΓ ρ σ hu T).trans
    ((quantumEntropyResolvent_isGreatest ρ σ hu).2 ⟨_,rfl⟩)

end TFIMCKG

