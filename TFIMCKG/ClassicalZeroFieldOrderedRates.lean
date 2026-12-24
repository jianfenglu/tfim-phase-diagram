module
public import TFIMCKG.ClassicalGrossBoundaryEndpoint
public import TFIMCKG.ClassicalHeatBathGap
public import TFIMCKG.EntropyGapUpper

/-! At g=0 the Gibbs law is literally diagonal and a Gaussian proposal
only flips one measured spin. The weaker one-spin estimate in (7) of
the pinned manuscript already suffices: no positive-field locality,
ball-stability, sparse worldline, or imported quantum gap is needed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder

def zeroFieldClassicalFlipSquaredMass {L : ℕ} (b : Boundary) (K : ℝ)
    (f : ClassicalConfiguration L→ℝ) : ℝ :=
  ∑ x : Site L,∑ s, classicalGibbsProb b K s*(f (flip x s)-f s)^2

/-- Exactly the part of manuscript (7) used at g=0. The variance threshold
one half follows eventually from 1 minus an exponentially small bad mass. -/
def HasZeroFieldClassicalFlipWitness (L : ℕ) (b : Boundary) (K q : ℝ) : Prop :=
  ∃ f : ClassicalConfiguration L→ℝ,
    (∑ s,classicalGibbsProb b K s*f s)=0 ∧
      (1/2:ℝ)≤classicalCentredMoment b K f ∧
      zeroFieldClassicalFlipSquaredMass b K f≤q

theorem tfim_zero_field_native_gap_le_of_flip_witness (K : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ (L : ℕ) (b : Boundary) (q : ℝ),0<L →
      HasZeroFieldClassicalFlipWitness L b K q → tfimGaussianKMSGap L b K 0≤C*q := by
  obtain ⟨lo,hlo,C,hC,hRates⟩ := classical_rate_heatBath_comparison K
  refine ⟨C,hC,?_⟩
  intro L b q hL hW
  obtain ⟨f,hMean,hVar,hFlip⟩ := hW
  let π := classicalGibbsProb (L:=L) b K
  let d := tfimGaussianKMSGap L b K 0
  have hd : 0≤d := (tfimGaussianKMSGap_characterization L b K 0 hL).1.le
  have hRate (x : Site L) (s : ClassicalConfiguration L) : classicalCKGRate b K x s≤C :=
    ((hRates (classicalFlipEnergy b K x s) (abs_classicalFlipEnergy_le b K x s)).2.trans
      ((mul_le_mul_of_nonneg_left (classicalHeatBathFlipRate_le_one _) hC.le).trans_eq (mul_one _)))
  have hScale : classicalDirichlet π (fun _ _=>C) f=(C/2)*zeroFieldClassicalFlipSquaredMass b K f := by
    unfold classicalDirichlet zeroFieldClassicalFlipSquaredMass
    rw [show C/2=(1/2:ℝ)*C by ring,mul_assoc]
    congr 1
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    change π s*C*(f (flip x s)-f s)^2=C*(π s*(f (flip x s)-f s)^2)
    ring
  have hForm := classicalDirichlet_rate_mono π (fun s=>(classicalGibbsProb_pos b K s).le)
    (classicalCKGRate b K) (fun _ _=> C) hRate f
  have hHalf : d*(1/2)≤(C/2)*q :=
    (mul_le_mul_of_nonneg_left hVar hd).trans
      ((tfim_diagonal_poincare L b K hL f hMean).trans
        ((hForm.trans_eq hScale).trans (mul_le_mul_of_nonneg_left hFlip (by positivity))))
  change d≤C*q
  nlinarith only [hHalf]

/-- Pinned Theorem 1.1(2) at zero transverse field, in the manuscript's
positive free and even-periodic volume families and physical per-site clock.
The time lower bound is over each time satisfying the quarter-trace criterion. -/
def ZeroFieldManuscriptOrderedSlowdown (K : ℝ) : Prop :=
  ∃ D d : ℝ,0<D ∧ 0<d ∧ ∃ N : ℕ,∀ (L : ℕ) (b : Boundary),N≤L →
    zeroFieldClassicalManuscriptVolumes L b →
    let σ := gibbsDensity _ (hamiltonian_isHermitian L b K 0)
    let η := D*Real.exp (-(d*(L:ℝ)))
    tfimGaussianKMSGap L b K 0≤η ∧
    (∀ α : ℝ, (∀ ρ : FaithfulDensityMatrix (ClassicalConfiguration L),
      α*umegakiEntropy ρ σ≤gaussianEntropyProduction (hamiltonian_isHermitian L b K 0)
        (pauliProposals L) ρ) → α≤2*η) ∧
    (∀ t : ℝ,0≤t → (∀ ρ : SpinCutMatrix (Site L),
      ρ.PosSemidef → ρ.trace=1 → matrixTraceNorm
        (gaussianStateEvolution (hamiltonian_isHermitian L b K 0) (pauliProposals L) t ρ -
          σ.matrix)/2≤1/4) → (Real.log 2/D)*Real.exp (d*(L:ℝ))≤t)

private theorem zero_field_manuscript_ordered_rates_of_native_gap
    (K D d : ℝ) (hD : 0<D) (hd : 0<d) (N : ℕ)
    (hGap : ∀ (L : ℕ) (b : Boundary),N≤L → zeroFieldClassicalManuscriptVolumes L b →
      tfimGaussianKMSGap L b K 0≤D*Real.exp (-(d*(L:ℝ)))) :
    ZeroFieldManuscriptOrderedSlowdown K := by
  refine ⟨D,d,hD,hd,N,?_⟩
  intro L b hN hb σ η
  have hL : 0<L := by cases b <;> simp [zeroFieldClassicalManuscriptVolumes] at hb <;> tauto
  have hG : tfimGaussianKMSGap L b K 0≤η := hGap L b hN hb
  refine ⟨hG,fun α hα => (tfimGaussian_MLSI_rate_le_two_mul_KMSGap L b K 0 α hL hα).trans
    (mul_le_mul_of_nonneg_left hG (by norm_num)),?_⟩
  intro t ht hMix
  have hpos := (tfimGaussianKMSGap_characterization L b K 0 hL).1
  calc
    _ = Real.log 2 / η := by unfold η; rw [Real.exp_neg]; field_simp
    _ ≤ Real.log 2 / tfimGaussianKMSGap L b K 0 :=
      div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hpos hG
    _ ≤ t := tfimGaussianStateEvolution_log_two_div_gap_le_of_half_trace_le_quarter L b K 0 t hL ht hMix

/-- Static route from the measured one-spin part of Proposition 3.1,
without imposing a ball-radius stability or mentioning a sampler rate
in the external premise. -/
theorem tfim_zero_field_ordered_rates_from_flip_witness (K P a : ℝ)
    (hP : 0<P) (ha : 0<a) (N : ℕ)
    (hStatic : ∀ (L : ℕ) (b : Boundary), N≤L → zeroFieldClassicalManuscriptVolumes L b →
      HasZeroFieldClassicalFlipWitness L b K (P*Real.exp (-(a*(L:ℝ))))) :
    ZeroFieldManuscriptOrderedSlowdown K := by
  obtain ⟨C,hC,h⟩ := tfim_zero_field_native_gap_le_of_flip_witness K
  apply zero_field_manuscript_ordered_rates_of_native_gap K (C*P) a (mul_pos hC hP) ha N
  intro L b hN hb
  have hL : 0<L := by cases b <;> simp [zeroFieldClassicalManuscriptVolumes] at hb <;> tauto
  exact (h L b _ hL (hStatic L b hN hb)).trans_eq (by ring)

/-- Alternate source-normalized endpoint when a *classical* low-temperature
heat-bath gap bound is the supplied external result. -/
theorem tfim_zero_field_ordered_rates_from_classical_gap (K P a : ℝ)
    (hP : 0<P) (ha : 0<a) (N : ℕ)
    (hClassical : ∀ (L : ℕ) (b : Boundary), N≤L → zeroFieldClassicalManuscriptVolumes L b →
      classicalHeatBathGap L b K ≤ P*Real.exp (-(a*(L:ℝ)))) :
    ZeroFieldManuscriptOrderedSlowdown K := by
  obtain ⟨lo,hlo,C,hC,h⟩ := tfim_zero_field_gap_heatBath_comparison K
  apply zero_field_manuscript_ordered_rates_of_native_gap K (C*P) a (mul_pos hC hP) ha N
  intro L b hN hb
  have hL : 0<L := by cases b <;> simp [zeroFieldClassicalManuscriptVolumes] at hb <;> tauto
  exact ((h L b hL).2.trans (mul_le_mul_of_nonneg_left (hClassical L b hN hb) hC.le)).trans_eq (by ring)

end TFIMCKG
