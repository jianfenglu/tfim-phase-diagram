module

public import TFIMCKG.NewResults.Assembly.Time
public import TFIMCKG.CriticalTFIMDarkRates
public import TFIMCKG.ClassicalCriticalTraceMixing
public import TFIMCKG.FieldCutThermalCriticalRates
public import TFIMCKG.RegionalStateDistance

/-! Worst-case half-trace mixing of the physical Gaussian evolution. -/
@[expose] public noncomputable section
set_option autoImplicit false
open scoped Matrix ComplexOrder
namespace TFIMCKG.Mixing

/-- A common upper bound for every initial density matrix, including singular ones. -/
def Mixed (L : ℕ) (b : Boundary) (K g ε t : ℝ) : Prop :=
  ∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
    ρ.PosSemidef → ρ.trace = 1 →
      matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian L b K g)
        (pauliProposals L) t ρ - gibbsState _ (hamiltonian_isHermitian L b K g)) / 2 ≤ ε

/-- Worst-case mixing time. The universal state bound is the supremum bound
    in main.tex. The time set is nonempty for physical parameters and positive error. -/
def mixingTime (L : ℕ) (b : Boundary) (K g ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ Mixed L b K g ε t}

theorem upper {L : ℕ} {b : Boundary} {K g ε t : ℝ} (ht : 0 ≤ t)
    (h : Mixed L b K g ε t) : mixingTime L b K g ε ≤ t :=
  csInf_le (show BddBelow {u : ℝ | 0 ≤ u ∧ Mixed L b K g ε u} from
    ⟨0,fun _ hx => hx.1⟩) ⟨ht,h⟩

/-- A positive finite-volume gap rules out an empty infimum. -/
theorem timeSet_nonempty {L : ℕ} {b : Boundary} {K g ε : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K) (hg : 0 ≤ g) (hε : 0 < ε) :
    {t : ℝ | 0 ≤ t ∧ Mixed L b K g ε t}.Nonempty := by
  let r := tfimGaussianKMSGap L b K g
  have hr : 0 < r := (tfimGaussianKMSGap_characterization L b K g hL).1
  let B := (L:ℝ)^2 / 2 * (Real.log 2+4*K+2*g) + Real.log (1 / (2*ε))
  let t := max 0 (B/r)
  have ht : 0 ≤ t := le_max_left _ _
  have hb : B ≤ r*t := by
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp (le_max_right _ _)
  exact ⟨t,ht,tfim_trace_distance_of_clock L b K g ε t hK hg hL hε ht hb⟩

theorem lower {L : ℕ} {b : Boundary} {K g ε T : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K) (hg : 0 ≤ g) (hε : 0 < ε)
    (h : ∀ t : ℝ, 0 ≤ t → Mixed L b K g ε t → T ≤ t) :
    T ≤ mixingTime L b K g ε :=
  le_csInf (timeSet_nonempty hL hK hg hε) (fun u hu => h u hu.1 hu.2)

theorem mixingTime_nonneg {L : ℕ} (b : Boundary) {K g ε : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K) (hg : 0 ≤ g) (hε : 0 < ε) :
    0 ≤ mixingTime L b K g ε :=
  lower hL hK hg hε fun _ ht _ => ht

/-- The set whose supremum occurs in the definition of worst-case mixing. -/
def distances (L : ℕ) (b : Boundary) (K g t : ℝ) : Set ℝ :=
  {d | ∃ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
      matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian L b K g)
        (pauliProposals L) t ρ - gibbsState _ (hamiltonian_isHermitian L b K g)) / 2 = d}

/-- At nonnegative time the universal formulation is exactly the supremum
inequality. Both nonemptiness and boundedness are proved here. -/
theorem mixed_iff_sup {L : ℕ} {b : Boundary} {K g ε t : ℝ} (ht : 0 ≤ t) :
    Mixed L b K g ε t ↔ sSup (distances L b K g t) ≤ ε := by
  let hQ := hamiltonian_isHermitian L b K g
  have hs : (distances L b K g t).Nonempty :=
    ⟨_,gibbsState _ hQ,(gibbsState_posDef _ hQ).posSemidef,gibbsState_trace _ hQ,rfl⟩
  have hb : BddAbove (distances L b K g t) := by
    refine ⟨1,?_⟩
    rintro d ⟨ρ,hρ,htr,rfl⟩
    have hc := gaussianStateEvolution_trace_norm_contractive hQ (pauliProposals L)
      (pauliProposals_isHermitian L) t ht ρ
    rw [matrixTraceNorm_posSemidef_one hρ htr] at hc
    have hx := matrixTraceNorm_triangle (gaussianStateEvolution hQ (pauliProposals L) t ρ)
      0 (gibbsState _ hQ)
    rw [matrixTraceNorm_sub_comm 0,sub_zero,sub_zero,
      matrixTraceNorm_posSemidef_one (gibbsState_posDef _ hQ).posSemidef
        (gibbsState_trace _ hQ)] at hx
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      (hx.trans (by linarith only [hc]))
  rw [csSup_le_iff hb hs]
  constructor
  · rintro hm d ⟨ρ,hρ,htr,rfl⟩
    exact hm ρ hρ htr
  · intro h ρ hρ htr
    exact h _ ⟨ρ,hρ,htr,rfl⟩

/-- The literal infimum of times satisfying the worst-case supremum bound. -/
theorem mixingTime_eq_inf_sup (L : ℕ) (b : Boundary) (K g ε : ℝ) :
    mixingTime L b K g ε =
      sInf {t : ℝ | 0 ≤ t ∧ sSup (distances L b K g t) ≤ ε} := by
  unfold mixingTime
  congr 1
  ext t
  exact and_congr_right fun ht => mixed_iff_sup ht

end TFIMCKG.Mixing
