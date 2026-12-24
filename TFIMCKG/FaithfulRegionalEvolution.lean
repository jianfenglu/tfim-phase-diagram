module
public import TFIMCKG.PhysicalSemigroupTraceDual
public import TFIMCKG.QuantumEntropyDPI
public import TFIMCKG.EntropyDissipation

/-! The faithful state trajectory and its entropy derivative for the
actual regional observable/state evolutions. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra BigOperators
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

theorem gaussianStateEvolution_eq_canonicalKrausOutput {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) {t : ℝ} (ht : 0≤t) (ρ : Matrix n n ℂ) :
    let Φ := gaussianRegionalSemigroupCP hQ p hp t ht
    gaussianStateEvolution hQ p t ρ = entropyKrausOutput (entropyCanonicalKraus Φ.toLinearMap) ρ := by
  intro Φ
  let Γ := entropyCanonicalKraus Φ.toLinearMap
  have hΦ := (entropyCanonicalKraus_of_unital_cp Φ (gaussianRegionalSemigroupCP_unital hQ p hp t ht)).1
  apply Matrix.ext_iff_trace_mul_left.mpr;intro X
  rw [gaussianStateEvolution_trace_dual hQ p hp]
  change (Φ X*ρ).trace=(X*entropyKrausOutput Γ ρ).trace
  rw [hΦ];simp only [entropyKrausChannel,entropyKrausOutput,Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl;intro a _
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm (Γ a)ᴴ]
  simp only [mul_assoc]
  rfl

theorem gaussianStateEvolution_positive {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) {t : ℝ} (ht : 0≤t)
    {ρ : Matrix n n ℂ} (hρ : 0≤ρ) : 0≤gaussianStateEvolution hQ p t ρ := by
  rw [gaussianStateEvolution_eq_canonicalKrausOutput hQ p hp ht,entropyKrausOutput]
  apply Finset.sum_nonneg
  exact fun i _=>((Matrix.nonneg_iff_posSemidef.mp hρ).mul_mul_conjTranspose_same _).nonneg

theorem gaussianStateEvolution_trace {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) {t : ℝ} (ht : 0≤t) (ρ : Matrix n n ℂ) :
    (gaussianStateEvolution hQ p t ρ).trace=ρ.trace := by
  have h := gaussianStateEvolution_trace_dual hQ p hp t (1 : Matrix n n ℂ) ρ
  change (1*gaussianStateEvolution hQ p t ρ).trace=((gaussianRegionalSemigroupCP hQ p hp t ht) 1*ρ).trace at h
  simpa [gaussianRegionalSemigroupCP_unital hQ p hp t ht] using h

private theorem frDominate (ρ σ : Matrix n n ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    ∃a : ℝ,0<a ∧ a • σ ≤ ρ := by
  obtain ⟨b,hb,hbρ⟩ := (CFC.exists_pos_algebraMap_le_iff ρ hρ.isHermitian).2
    (fun _ hx=>hρ.isStrictlyPositive.spectrum_pos hx)
  let a := b/(1+‖σ‖)
  have ha : 0<a := div_pos hb (by positivity)
  have hs := IsSelfAdjoint.le_algebraMap_norm_self σ hσ.isHermitian
  have hs' : σ≤‖σ‖ • (1 : Matrix n n ℂ) := by simpa only [Algebra.algebraMap_eq_smul_one] using hs
  refine ⟨a,ha,(smul_le_smul_of_nonneg_left hs' ha.le).trans ?_⟩
  rw [smul_smul]
  apply le_trans _ hbρ
  rw [Algebra.algebraMap_eq_smul_one]
  apply smul_le_smul_of_nonneg_right _ (zero_le_one : (0:Matrix n n ℂ)≤1)
  change b/(1+‖σ‖)*‖σ‖≤b
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)];linarith

theorem gaussianStateEvolution_posDef {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) {t : ℝ} (ht : 0≤t)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) : (gaussianStateEvolution hQ p t ρ).PosDef := by
  let σ := gibbsState Q hQ
  let Φ := gaussianStateEvolution hQ p t
  have hσ : σ.PosDef := gibbsState_posDef Q hQ
  obtain ⟨a,ha,hle⟩ := frDominate ρ σ hρ hσ
  have h := gaussianStateEvolution_positive hQ p hp ht (sub_nonneg.mpr hle)
  change 0≤Φ (ρ-a • σ) at h
  rw [map_sub,RCLike.real_smul_eq_coe_smul (K:=ℂ) a σ,map_smul] at h
  have hfix : Φ σ=σ := gaussianStateEvolution_gibbs hQ p hp t
  rw [hfix,←RCLike.real_smul_eq_coe_smul (K:=ℂ) a σ] at h
  have hh := (hσ.smul ha).add_posSemidef (Matrix.nonneg_iff_posSemidef.mp h)
  rw [show a • σ+(Φ ρ-a • σ)=Φ ρ by abel] at hh
  exact hh

def gaussianFaithfulEvolution {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (ρ : FaithfulDensityMatrix n) (t : ℝ) :
    FaithfulDensityMatrix n where
  matrix := gaussianStateEvolution hQ p (max 0 t) ρ.matrix
  posDef := gaussianStateEvolution_posDef hQ p hp (le_max_left ..) ρ.posDef
  trace_one := (gaussianStateEvolution_trace hQ p hp (le_max_left ..) ρ.matrix).trans ρ.trace_one

end TFIMCKG
