module
public import TFIMCKG.SpinCutGeometry
public import TFIMCKG.GaussianFormIdentity

/-! Single-flip energies and per-site heat-bath comparison on the two actual
square-lattice boundary carriers.  The degree bound does not count loops or
double edges at short periodic side length. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix

def classicalSpinEnergy {L : ℕ} (b : Boundary) (K : ℝ) (s : SpinConfig (Site L)) : ℝ :=
  -K * bondSum b s

def classicalFlipEnergy {L : ℕ} (b : Boundary) (K : ℝ) (x : Site L)
    (s : SpinConfig (Site L)) : ℝ :=
  classicalSpinEnergy b K (flip x s) - classicalSpinEnergy b K s

theorem classicalFlipEnergy_flip {L : ℕ} (b : Boundary) (K : ℝ) (x : Site L)
    (s : SpinConfig (Site L)) :
    classicalFlipEnergy b K x (flip x s) = -classicalFlipEnergy b K x s := by
  simp [classicalFlipEnergy]

theorem abs_bondSum_flip_sub {L : ℕ} (b : Boundary) (x : Site L)
    (s : SpinConfig (Site L)) : |bondSum b (flip x s) - bondSum b s| ≤ 8 := by
  classical
  let f (e : Finset (Site L)) (σ : SpinConfig (Site L)) := ∏ y ∈ e, spin (σ y)
  have hnorm (e : Finset (Site L)) (σ : SpinConfig (Site L)) : |f e σ| = 1 := by
    simp only [f, Finset.abs_prod]
    apply Finset.prod_eq_one
    intro y _
    cases h : σ y <;> norm_num [spin]
  have hne (e : Finset (Site L)) (hn : x ∉ e) : f e (flip x s) = f e s := by
    apply Finset.prod_congr rfl
    intro y hy
    rw [flip_apply_ne (show y ≠ x from fun h => hn (h ▸ hy))]
  let G := (bonds L b).filter (fun e => x ∈ e)
  have heq : bondSum b (flip x s)-bondSum b s =
      ∑ e ∈ G, (f e (flip x s) - f e s) := by
    change (∑ e ∈ bonds L b, f e (flip x s)) - (∑ e ∈ bonds L b, f e s) = _
    rw [← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro e he hnot
    have h : x ∉ e := fun hx => hnot (Finset.mem_filter.mpr ⟨he,hx⟩)
    rw [hne e h, sub_self]
  rw [heq]
  calc
    _ ≤ ∑ e ∈ G, |f e (flip x s) - f e s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ G, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      simpa only [hnorm, one_add_one_eq_two] using abs_sub (f e (flip x s)) (f e s)
    _ ≤ 8 := by
      have hc : (G.card : ℝ) ≤ 4 := by exact_mod_cast card_tfim_bonds_at_site_le_four b x
      simpa using (show (G.card : ℝ) * 2 ≤ 8 by linarith)

theorem abs_classicalFlipEnergy_le {L : ℕ} (b : Boundary) (K : ℝ) (x : Site L)
    (s : SpinConfig (Site L)) : |classicalFlipEnergy b K x s| ≤ 8*|K| := by
  rw [classicalFlipEnergy,classicalSpinEnergy,classicalSpinEnergy,← mul_sub,abs_mul,abs_neg,mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_bondSum_flip_sub b x s) (abs_nonneg _)

/-- One Gaussian Pauli flip channel (before adding the equal X and Y rates). -/
def classicalSingleFlipRate (d : ℝ) : ℝ := gaussianBohrPairWeight d d

def classicalHeatBathFlipRate (d : ℝ) : ℝ := (1+Real.exp d)⁻¹

theorem classicalSingleFlipRate_eq (d : ℝ) :
    classicalSingleFlipRate d =
      (gaussianNormalization * Real.sqrt Real.pi)^2 * Real.sqrt Real.pi *
        Real.exp (-((d+1)^2)/4) := by
  rw [classicalSingleFlipRate, gaussianBohrPairWeight_eq]
  congr 2
  ring

theorem classicalSingleFlipRate_pos (d : ℝ) : 0 < classicalSingleFlipRate d := by
  rw [classicalSingleFlipRate_eq]
  have hnorm : 0 < gaussianNormalization := by
    unfold gaussianNormalization
    exact div_pos (Real.rpow_pos_of_pos (div_pos (by norm_num) Real.pi_pos) _) (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos))
  positivity

theorem classicalSingleFlipRate_reflect (d : ℝ) :
    classicalSingleFlipRate (-d) = Real.exp d * classicalSingleFlipRate d := by
  simpa [classicalSingleFlipRate, show (d+d)/2 = d by ring] using gaussianBohrPairWeight_reflect d d

theorem classicalHeatBathFlipRate_pos (d : ℝ) : 0 < classicalHeatBathFlipRate d := by
  unfold classicalHeatBathFlipRate
  positivity

theorem classicalHeatBathFlipRate_le_one (d : ℝ) : classicalHeatBathFlipRate d ≤ 1 := by
  unfold classicalHeatBathFlipRate
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos d])

/-- Ratio bounds are uniform in L,b,x,s, and include the physical doubling from X and Y. -/
theorem classical_rate_heatBath_comparison (K : ℝ) :
    ∃ lo > (0:ℝ), ∃ hi > (0:ℝ), ∀ d : ℝ, |d| ≤ 8*|K| →
      lo * classicalHeatBathFlipRate d ≤ 2 * classicalSingleFlipRate d ∧
      2 * classicalSingleFlipRate d ≤ hi * classicalHeatBathFlipRate d := by
  let M := 8*|K|
  let R (d : ℝ) := 2 * classicalSingleFlipRate d * (1+Real.exp d)
  have hR : Continuous R := by
    change Continuous fun d : ℝ => 2 * classicalSingleFlipRate d * (1+Real.exp d)
    simp_rw [classicalSingleFlipRate_eq]
    fun_prop
  have hpos (d : ℝ) : 0 < R d := mul_pos (mul_pos (by norm_num) (classicalSingleFlipRate_pos d)) (add_pos zero_lt_one (Real.exp_pos d))
  have hm : -M ≤ M := by dsimp [M]; linarith [abs_nonneg K]
  obtain ⟨u,hu,humin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hm) hR.continuousOn
  obtain ⟨v,hv,hvmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hm) hR.continuousOn
  refine ⟨R u,hpos _,R v,hpos _,?_⟩
  intro d hd
  have hh : d ∈ Set.Icc (-M) M := abs_le.mp hd
  have hden : 0 < 1+Real.exp d := by positivity
  constructor
  · rw [classicalHeatBathFlipRate, ← div_eq_mul_inv]
    exact (div_le_iff₀ hden).mpr (humin hh)
  · rw [classicalHeatBathFlipRate, ← div_eq_mul_inv]
    exact (le_div_iff₀ hden).mpr (hvmax hh)

end TFIMCKG

