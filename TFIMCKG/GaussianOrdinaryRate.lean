module
public import TFIMCKG.GaussianWorstCaseTraceMixing
public import TFIMCKG.EntropyGapUpper
import all TFIMCKG.RegionalDuhamel
/-! Nonnegativity of ordinary entropy production is derived for the actual
Gaussian physical semigroup (CPTP + invariant), and its optimal ordinary
MLSI rate is a genuine admissible variational optimum in positive volume. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder CStarAlgebra Topology
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

theorem gaussianFaithfulEvolution_at_zero {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (ρ : FaithfulDensityMatrix n) :
    gaussianFaithfulEvolution hQ p hp ρ 0=ρ := by
  have ext {a b : FaithfulDensityMatrix n} (h : a.matrix=b.matrix) : a=b := by cases a; cases b; congr
  apply ext
  change gaussianStateEvolution hQ p (max 0 0) ρ.matrix=ρ.matrix
  rw [max_self,gaussianStateEvolution_eq_physical_exp]
  let T:=(gaussianGeneratorLinearMap hQ p).toContinuousLinearMap
  change (NormedSpace.exp (((0:ℝ):ℂ) • T)) ρ.matrix=ρ.matrix
  calc
    _ = NormedSpace.exp ((0:ℝ) • T) ρ.matrix := by congr 2
    _ = _ := dExpEval_zero T ρ.matrix

theorem gaussianEntropyProduction_nonneg {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (ρ : FaithfulDensityMatrix n) :
    0≤gaussianEntropyProduction hQ p ρ := by
  let γ:=gaussianFaithfulEvolution hQ p hp ρ
  let σ:=gibbsDensity Q hQ
  let f (t:ℝ):=umegakiEntropy (γ t) σ
  have h0 : γ 0=ρ := gaussianFaithfulEvolution_at_zero hQ p hp ρ
  have hd:=gaussianFaithfulEvolution_entropy_hasDerivWithinAt hQ p hp ρ (le_refl (0:ℝ))
  change HasDerivWithinAt f (-gaussianEntropyProduction hQ p (γ 0)) (Ici 0) 0 at hd
  rw [h0] at hd
  have hmono (t : ℝ) (ht : 0≤t) : f t≤f 0 := by
    let Φ:=gaussianRegionalSemigroupCP hQ p hp t ht
    let Γ:=entropyCanonicalKraus Φ.toLinearMap
    have hu := (entropyCanonicalKraus_of_unital_cp Φ (gaussianRegionalSemigroupCP_unital hQ p hp t ht)).2
    change umegakiEntropy (γ t) σ ≤umegakiEntropy (γ 0) σ
    rw [h0]
    apply umegakiEntropy_kraus_dpi Γ hu
    · change gaussianStateEvolution hQ p (max 0 t) ρ.matrix=_
      rw [max_eq_right ht]
      exact gaussianStateEvolution_eq_canonicalKrausOutput hQ p hp ht ρ.matrix
    · apply (gaussianStateEvolution_gibbs hQ p hp t).symm.trans
      exact gaussianStateEvolution_eq_canonicalKrausOutput hQ p hp ht σ.matrix
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ)∉Ioi 0 from lt_irrefl _)).mp hd.Ioi_of_Ici
  suffices hn : -gaussianEntropyProduction hQ p ρ≤0 by linarith
  apply le_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmono t (le_of_lt ht))) (sub_nonneg.mpr (le_of_lt ht))

/-- No cap is put into this variational definition. -/
def tfimAdmissibleOrdinaryRates (L : ℕ) (b : Boundary) (K g : ℝ) : Set ℝ :=
  {α | ∀ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
    α*umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g))≤
      gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ}
def tfimGaussianOrdinaryMLSI (L : ℕ) (b : Boundary) (K g : ℝ) : ℝ :=
  sSup (tfimAdmissibleOrdinaryRates L b K g)

theorem tfimGaussianOrdinaryMLSI_characterization (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0<L) :
    IsGreatest (tfimAdmissibleOrdinaryRates L b K g) (tfimGaussianOrdinaryMLSI L b K g) ∧
    0≤tfimGaussianOrdinaryMLSI L b K g := by
  let A:=tfimAdmissibleOrdinaryRates L b K g
  have hz : 0∈A := by
    intro ρ
    simpa only [zero_mul] using gaussianEntropyProduction_nonneg
      (hamiltonian_isHermitian L b K g) (pauliProposals L) (pauliProposals_isHermitian L) ρ
  have hb : BddAbove A := ⟨2*tfimGaussianKMSGap L b K g,
    fun a h=>tfimGaussian_MLSI_rate_le_two_mul_KMSGap L b K g a hL h⟩
  have hm : sSup A∈A := by
    intro ρ
    let D:=umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g))
    have hD : 0≤D := umegakiEntropy_nonneg _ _
    rcases hD.eq_or_lt with h|h
    · change sSup A*D≤_
      rw [←h,mul_zero]
      exact gaussianEntropyProduction_nonneg _ _ (pauliProposals_isHermitian L) _
    · apply (le_div_iff₀ h).mp
      exact csSup_le ⟨0,hz⟩ (fun a ha => (le_div_iff₀ h).mpr (ha ρ))
  exact ⟨⟨hm,fun _ ha=>le_csSup hb ha⟩,le_csSup hb hz⟩
end TFIMCKG

