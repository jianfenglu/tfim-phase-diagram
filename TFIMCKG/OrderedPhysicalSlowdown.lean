module

public import TFIMCKG.OrderedCutBridge
public import TFIMCKG.OrderedGapIdentity
public import TFIMCKG.OrderedRateEnvelope

/-! # From a static ordered witness to exponential CKG slowdown
The dynamical part of the ordered proof is unconditional: a witness in the
equal-time **quantum** Born law with the requirements of Proposition 3.1
implies exponential slowdown of the actual Gaussian sampler. No a priori
locality, spectral, or mixing hypothesis remains. -/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped BigOperators Matrix

/-- The precise static input used from Proposition 3.1. Stability holds against
*arbitrary* changes in one ball when the original spin is good, not just
changes that stay in the good event. -/
def HasOrderedBallWitness (L : ℕ) (b : Boundary) (K g : ℝ) (r : ℕ) (p : ℝ) : Prop :=
  ∃ (good : Set (SpinConfig (Site L))) (F : SpinConfig (Site L) → ℝ),
    (∀ s, |F s| ≤ 1) ∧ (∀ s ∈ good, |F s| = 1) ∧
    (gibbsState _ (hamiltonian_isHermitian L b K g) * Matrix.diagonal (fun s => (F s : ℂ))).trace = 0 ∧
    (∀ i : Site L, stableOffRegion (spinLightConeBall b i r : Set (Site L)) good F) ∧
    orderedGibbsBadMass _ (hamiltonian_isHermitian L b K g) good ≤ p

/-- Exponential smallness of the actual KMS gap, conditional only on existence
of the manuscript's stable Born-law observables on the spatial balls of
radius ⌊L/1000⌋. The conclusion is uniform in the side length. -/
theorem tfim_KMSGap_exponential_of_ordered_witness (b : Boundary) (K g P a : ℝ)
    (ha : 0 < a) (hP : 0 ≤ P) (N : ℕ)
    (hStatic : ∀ L ≥ N, HasOrderedBallWitness L b K g (L/1000) (P*Real.exp (-(a*(L:ℝ))))) :
    ∃ D d : ℝ, 0 < D ∧ 0 < d ∧ ∃ N' : ℕ, ∀ L ≥ N',
      tfimGaussianKMSGap L b K g ≤ D * Real.exp (-(d*(L:ℝ))) := by
  obtain ⟨M,C,c,hM,hC,hc,hB⟩ := tfim_orderedParent_rayleigh_of_witness K g
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (2*P/a)
  let k := min a (c/2000)
  have hk : 0 < k := lt_min ha (by positivity)
  let D := 32*(M*P+C)/k^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D+1,k/2,by positivity,by positivity,max N (max N₁ 2000),?_⟩
  intro L hL
  have h1 : N ≤ L := (le_max_left _ _).trans hL
  have h2 := (le_max_left N₁ 2000).trans ((le_max_right N _).trans hL)
  have h3 := (le_max_right N₁ 2000).trans ((le_max_right N _).trans hL)
  have hL0 : 0 < L := by omega
  have hr : 0 < L/1000 := by omega
  have hrC : (L:ℝ) ≤ 2000*(L/1000 : ℕ) := by exact_mod_cast (show L ≤ 2000*(L/1000) by omega)
  have hPbound : 2*P ≤ a*(L:ℝ) := by
    have h := (div_le_iff₀ ha).mp (hN₁.trans (Nat.cast_le.mpr h2))
    linarith
  have hexp : P*Real.exp (-(a*(L:ℝ))) ≤ 1/2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.add_one_le_exp (a*(L:ℝ))]
  obtain ⟨good,F,hF,hUnit,hCent,hStable,hp⟩ := hStatic L h1
  let p := orderedGibbsBadMass _ (hamiltonian_isHermitian L b K g) good
  have hhalf : p ≤ 1/2 := hp.trans hexp
  have hgap := hB L b _ hr good F hF hUnit hCent hStable (by change p < 1; linarith [hhalf])
  rw [tfim_orderedRayleigh_sInf_eq_KMSGap L b K g hL0] at hgap
  have hp' : p ≤ P*Real.exp (-(k*(L:ℝ))) :=
    hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg L)))) hP)
  have hrad : k*(L:ℝ) ≤ c*(L/1000 : ℕ) := by
    calc
      _ ≤ (c/2000)*(L:ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg L)
      _ ≤ (c/2000)*(2000*(L/1000 : ℕ)) := mul_le_mul_of_nonneg_left hrC (by positivity)
      _ = _ := by ring
  have he' : C*Real.exp (-c*(L/1000 : ℕ)) ≤ C*Real.exp (-(k*(L:ℝ))) := by
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hrad)) hC
  have hEnv := ordered_rate_envelope k (L:ℝ) M P C p (C*Real.exp (-c*(L/1000 : ℕ))) hk
    (Nat.cast_nonneg _) hM hP hC (orderedGibbsBadMass_nonneg _ _) (by positivity) hp' he' hhalf
  calc
    _ ≤ D * Real.exp (-(k*(L:ℝ)/2)) := hgap.trans hEnv
    _ ≤ (D+1) * Real.exp (-(k*(L:ℝ)/2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = (D+1) * Real.exp (-(k/2*(L:ℝ))) := by ring_nf

end TFIMCKG
