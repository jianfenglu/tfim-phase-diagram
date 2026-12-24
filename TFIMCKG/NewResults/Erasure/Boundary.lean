module

public import TFIMCKG.NewResults.Erasure.Split
public import TFIMCKG.NewResults.Erasure.Product
public import TFIMCKG.NewResults.Erasure.Row

/-! The true prefix cost in the whole square, Appendix L.2.3, p. 157.
One weight change enters the partial trace estimate and two more return
to the original right-weighted norm. -/

public section
namespace TFIMCKG
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ContinuousFunctionalCalculus

variable {m L : ℕ} {K g : ℝ}

private theorem erasure_change {n : Type*} [Fintype n] [DecidableEq n]
    (hm : 0 < m) (X : Matrix n n ℂ) (σ ν : FaithfulDensityMatrix n) :
    let s := (2 * (m : ℝ))⁻¹
    schattenEven m (X * σ.matrix ^ s) ≤
      schattenEven m (X * ν.matrix ^ s) * ‖ν.matrix ^ (-s) * σ.matrix ^ s‖ := by
  intro s
  have h := schattenEven_mul_right_le hm (X * ν.matrix ^ s) (ν.matrix ^ (-s) * σ.matrix ^ s)
  rwa [mul_assoc X, ← mul_assoc (ν.matrix ^ s), CFC.rpow_mul_rpow_neg s ν.posDef.isStrictlyPositive,
    one_mul] at h

/-- The two normalized changes of weight for any set of removed bonds. -/
theorem erasure_bond_weights (hm : 0 < m) (b : Boundary)
    (hsmall : 10 * max |K| |g| * |(2 * (m : ℝ))⁻¹| ≤ 1/2)
    {E : Finset (Finset (Site L))} (hE : E ⊆ bonds L b) :
    let s := (2 * (m : ℝ))⁻¹
    let σ := (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let ν := (gibbsDensity _ (hamiltonian_sub_cutBonds_isHermitian b K g E)).matrix
    let D := Real.exp (8 * |K| * E.card * s)
    ‖σ ^ (-s) * ν ^ s‖ ≤ D ∧ ‖ν ^ (-s) * σ ^ s‖ ≤ D := by
  intro s σ ν D
  have a := hamiltonian_isHermitian L b K g
  have c := hamiltonian_sub_cutBonds_isHermitian b K g E
  obtain ⟨hf, hr⟩ := cut_bond_flow_norm_le hE (show 0 ≤ s by unfold s; positivity) hsmall
  have h : Real.exp (4 * |K| * E.card * s) * Real.exp (4 * |K| * E.card * s) = D := by
    rw [← Real.exp_add]
    unfold D
    congr 1
    ring
  exact ⟨(gibbsDensity_rpow_compare hm _ _ a c).trans
    ((mul_le_mul hr hf (norm_nonneg _) (Real.exp_pos _).le).trans_eq h),
    (gibbsDensity_rpow_compare hm _ _ c a).trans
    ((mul_le_mul hf hr (norm_nonneg _) (Real.exp_pos _).le).trans_eq h)⟩

theorem erasure_prefix_cost (hm : 0 < m) (b : Boundary)
    (hsmall : 10 * max |K| |g| * |(2 * (m : ℝ))⁻¹| ≤ 1/2)
    (S : Finset (Site L)) (F : SpinCutMatrix (Site L)) :
    let s := (2 * (m : ℝ))⁻¹
    let σ := (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let E := spinCrossingBonds (bonds L b) S
    schattenEven m (spinPrefix S σ F * σ ^ s) ≤
      schattenEven m (F * σ ^ s) * Real.exp (24 * |K| * E.card * s) := by
  intro s σ E
  let ρ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
  let ν := gibbsDensity _ (hamiltonian_sub_cutBonds_isHermitian b K g E)
  let D := Real.exp (8 * |K| * E.card * s)
  have he : E ⊆ bonds L b := fun e h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  obtain ⟨ha, hb⟩ := erasure_bond_weights hm b hsmall he
  obtain ⟨C,hC,hsplit⟩ := erasure_cut_split b K g S
  have hp := regionalCompressedHamiltonian_hermitian b K g S
  have h := schattenEven_spinPrefix_product hm S ρ ν (gibbsDensity _ hp) (gibbsDensity C hC)
    (gibbsDensity_split_rpow _ _ _ _ _ _ _ hsplit) F
  have hD : 0 ≤ D := (Real.exp_pos _).le
  have hcost : D * D * D = Real.exp (24 * |K| * E.card * s) := by
    unfold D
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [← hcost, ← mul_assoc, ← mul_assoc]
  have h₁ := (erasure_change hm F ν ρ).trans
    (mul_le_mul_of_nonneg_left ha (schattenEven_nonneg _ _))
  have h₂ := h.trans (mul_le_mul h₁ hb (norm_nonneg _)
    (mul_nonneg (schattenEven_nonneg _ _) hD))
  exact (erasure_change hm _ ρ ν).trans (mul_le_mul h₂ hb (norm_nonneg _)
    (mul_nonneg (mul_nonneg (schattenEven_nonneg _ _) hD) hD))

/-- One uniform exponential works along the entire row order, including
the empty and full prefixes and either boundary convention. -/
theorem erasure_row_cost (hm : 0 < m) (b : Boundary)
    (hsmall : 10 * max |K| |g| * |(2 * (m : ℝ))⁻¹| ≤ 1/2)
    {k : ℕ} (hk : k ≤ L*L) (F : SpinCutMatrix (Site L)) :
    let s := (2 * (m : ℝ))⁻¹
    let σ := (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    schattenEven m (spinPrefix (erasureSites L k) σ F * σ ^ s) ≤
      schattenEven m (F * σ ^ s) * Real.exp (384 * |K| * L * s) := by
  intro s σ
  refine (erasure_prefix_cost hm b hsmall _ F).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (schattenEven_nonneg _ _))
  let E := spinCrossingBonds (bonds L b) (erasureSites L k)
  have he : (E.card : ℝ) ≤ 16 * L := by exact_mod_cast card_spinCrossingBonds_erasureSites_le b hk
  change 24 * |K| * (E.card : ℝ) * s ≤ _
  have hs : 0 ≤ s := by unfold s; positivity
  calc
    _ ≤ 24 * |K| * (16 * L) * s := by gcongr
    _ = _ := by ring

end TFIMCKG
