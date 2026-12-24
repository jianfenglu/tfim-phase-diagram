module

public import TFIMCKG.NewResults.Thermal.Cylinder
public import TFIMCKG.NewResults.Packing.Uniform
public import TFIMCKG.NewResults.Bootstrap.Transverse
import TFIMCKG.NewResults.Mask.Signed
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Square and signed estimates for physical traces

Appendix I.2–I.3 and I.5.1, L4536–4538, L4614–4636 and L4678–4684.
Each mesh limit is taken at fixed spatial volume. Continuity in the
transverse field then gives the same comparisons at the classical
endpoint. The critical signed estimate uses free sharpness.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open Filter
open scoped Topology

/-- Four copies of the original square and one doubled square have the
same number of sites. This is twice the physical pressure defect of (I.3). -/
def thermalSquareDefect (K g : ℝ) (L : ℕ) :=
  4 * thermalCylinderLogZ K g K K L L - thermalCylinderLogZ K g K K (L+L) (L+L)

theorem squareDefect_tendsto (K g : ℝ) (hg : 0 < g) (L : ℕ) :
    Tendsto (fun M => squareDefect K g M L) atTop (𝓝 (thermalSquareDefect K g L)) := by
  refine (((cylinderLogZ_tendsto K g K K hg L L).const_mul 4).sub
    (cylinderLogZ_tendsto K g K K hg (L+L) (L+L))).congr fun M => ?_
  rw [squareDefect, Nat.cast_add]
  ring

theorem thermalSquareDefect_continuous (K : ℝ) (L : ℕ) :
    Continuous (fun g => thermalSquareDefect K g L) :=
  (continuous_const.mul (thermalCylinderLogZ_continuous K K K L L)).sub
    (thermalCylinderLogZ_continuous K K K (L+L) (L+L))

private theorem le_at_field {g : ℝ} {f k : ℝ → ℝ} (hf : Continuous f) (hk : Continuous k)
    (he : ∀ u, g < u → u ≤ g + 1 → f u ≤ k u) : f g ≤ k g := by
  refine le_of_tendsto_of_tendsto (hf.continuousWithinAt (x := g) (s := Set.Ioi g)).tendsto
    hk.continuousWithinAt.tendsto ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one g))] with u hu hu'
  exact he u hu (show u < g + 1 from hu').le

private theorem bounds_at_field {g C : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ u, g < u → u ≤ g + 1 → 0 ≤ f u ∧ f u ≤ C) : 0 ≤ f g ∧ f g ≤ C :=
  ⟨le_at_field continuous_const hf (fun u hu hu' => (he u hu hu').1),
    le_at_field hf continuous_const (fun u hu hu' => (he u hu hu').2)⟩

/-- Uniform pressure control up to and including zero field. -/
theorem exists_uniform_thermalSquareDefect {G : ℝ} (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ, 0 ≤ g → g ≤ G → ∀ K : ℝ, 0 ≤ K →
      ∀ L : ℕ, 1 ≤ L → 0 ≤ thermalSquareDefect K g L ∧ thermalSquareDefect K g L ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_uniform_squareDefect (by linarith : 0 ≤ G + 1)
  refine ⟨C, hC, fun g hg hgG K hK L hL => bounds_at_field (g := g)
    (thermalSquareDefect_continuous K L) fun u hu hu' => ?_⟩
  have ht := squareDefect_tendsto K u (hg.trans_lt hu) L
  have hm (M : ℕ) := h u (hg.trans_lt hu) (hu'.trans (by linarith)) K hK M L hL
  exact ⟨ge_of_tendsto' ht fun M => (hm M).1, le_of_tendsto' ht fun M => (hm M).2⟩

/-- The reverse doubling comparison leaves the transverse seam arbitrary. -/
theorem thermalCylinderLogZ_double_le {K g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) (Y : ℝ)
    {w : ℕ} (hw : 1 ≤ w) (h : ℕ) :
    thermalCylinderLogZ K g K Y (w+w) h ≤ 2 * thermalCylinderLogZ K g K Y w h := by
  refine le_at_field (thermalCylinderLogZ_continuous K K Y (w+w) h)
    (continuous_const.mul (thermalCylinderLogZ_continuous K K Y w h)) fun u hu _ => ?_
  refine sub_nonpos.mp (le_of_tendsto' (cylinderLogZ_double_tendsto K u K Y
    (hg.trans_lt hu) w h) fun M => ?_)
  have he := cylinderLogZ_le_of_le hK u Y M h hw (Nat.le_add_right w w)
  rw [Nat.cast_add] at he
  apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < (w : ℝ))
  linarith only [he]

/-- The ordinary axial double cover has uniformly positive ratio (I.1). -/
theorem exists_uniform_thermal_double_ratio {G : ℝ} (hG : 0 ≤ G) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℝ, 0 ≤ g → g ≤ G → ∀ K : ℝ, 0 ≤ K →
      ∀ L : ℕ, 1 ≤ L → c ≤ Real.exp (thermalCylinderLogZ K g K K (L+L) L) /
        Real.exp (thermalCylinderLogZ K g K K L L) ^ 2 := by
  obtain ⟨C, _, h⟩ := exists_uniform_thermalSquareDefect hG
  refine ⟨Real.exp (-C / 2), Real.exp_pos _, fun g hg hgG K hK L hL => ?_⟩
  have hd := (h g hg hgG K hK L hL).2
  have hr := thermalCylinderLogZ_double_le hK hg K hL (L+L)
  rw [thermalCylinderLogZ_swap K g K K hg L (L+L)] at hr
  rw [sq, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
  unfold thermalSquareDefect at hd
  linarith only [hd, hr]

/-- Signed doubling, equation (I.7), with twice the pressure defect. -/
theorem thermalSeamLoss_double {K g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) {L : ℕ} (hL : 1 ≤ L) :
    2 * thermalSeamLoss K g K L L ≤
      thermalSeamLoss K g K (L+L) (L+L) + thermalSquareDefect K g L := by
  refine le_at_field (continuous_const.mul (thermalSeamLoss_continuous K K L L))
    ((thermalSeamLoss_continuous K K (L+L) (L+L)).add (thermalSquareDefect_continuous K L))
    fun u hu _ => ?_
  have hu' := hg.trans_lt hu
  exact le_of_tendsto_of_tendsto' ((seamLoss_tendsto K u K hu' L L).const_mul 2)
    ((seamLoss_tendsto K u K hu' (L+L) (L+L)).add (squareDefect_tendsto K u hu' L))
    fun M => seamLoss_double hK hu' M hL

theorem seamLoss_mono_coupling {K P g : ℝ} (hK : 0 ≤ K) (hKP : K ≤ P)
    (hg : 0 < g) (M w h : ℕ) : seamLoss K g K M w h ≤ seamLoss P g P M w h := by
  have hJ : 0 ≤ graphFKCoupling (V := CylinderVertex w h) M
      (cylinderCoupling (w := w) (h := h) K K K) g :=
    graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK)
  have hle : graphFKCoupling (V := CylinderVertex w h) M
      (cylinderCoupling (w := w) (h := h) K K K) g ≤
      graphFKCoupling M (cylinderCoupling P P P) g := by
    rintro (⟨p | p, t⟩ | z)
    · simp only [graphFKCoupling, cylinderCoupling, axialCoupling, ite_self]
      exact div_le_div_of_nonneg_right hKP (by positivity)
    · simp only [graphFKCoupling, cylinderCoupling, axialCoupling, ite_self]
      exact div_le_div_of_nonneg_right hKP (by positivity)
    · exact le_rfl
  have he := fieldLogZ_signed_ratio_antitone (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    hJ hle (fun e => (abs_sheetSign (transverseSwap w h M) e).le)
  rw [transverseSwap_coupling, transverseSwap_coupling] at he
  rw [← neg_le_neg_iff, seamLoss, seamLoss, neg_sub, neg_sub]
  exact he

/-- A common bound through the critical point, including the classical
endpoint. When approaching a field from above, the original coupling
stays below the new thermal threshold. -/
theorem exists_uniform_thermalSeamLoss_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    {G : ℝ} (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 0 ≤ g → g ≤ G → ∀ K : ℝ,
      0 ≤ K → K ≤ tfimThermalCriticalCoupling g → ∀ L : ℕ, 3 ≤ L →
        0 ≤ thermalSeamLoss K g K L L ∧ thermalSeamLoss K g K L L ≤ C := by
  obtain ⟨C, hC, h⟩ := critical_uniform_square_estimates hBG (by linarith : 0 ≤ G + 1)
  refine ⟨C, hC, fun g hg hgG K hK hk L hL => bounds_at_field (g := g)
    (thermalSeamLoss_continuous K K L L) fun u hu hu' => ?_⟩
  have hu₀ := hg.trans_lt hu
  have huK := hk.trans (tfimThermalCriticalCoupling_field_order hg hu.le
    (tfim_thermalOrderedSet_nonempty u hu₀.le))
  have ht := seamLoss_tendsto K u K hu₀ L L
  refine ⟨ge_of_tendsto' ht fun M => seamLoss_nonneg hK hu₀ hK M L L, le_of_tendsto ht ?_⟩
  filter_upwards [h u hu₀ (hu'.trans (by linarith)) L] with M hM
  exact (seamLoss_mono_coupling hK huK hu₀ M L L).trans (hM L hL le_rfl).2

/-- The uniform pressure and seam bounds together at the thermal threshold. -/
theorem critical_uniform_thermal_square_estimates_of_inputs
    (hBG : DisorderedBGPoissonFreeSharpness) {G : ℝ} (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 0 ≤ g → g ≤ G → ∀ L : ℕ, 3 ≤ L →
      let K := tfimThermalCriticalCoupling g
      thermalSquareDefect K g L ≤ C ∧ thermalSeamLoss K g K L L ≤ C := by
  obtain ⟨A, hA, ha⟩ := exists_uniform_thermalSquareDefect hG
  obtain ⟨B, hB, hb⟩ := exists_uniform_thermalSeamLoss_of_inputs hBG hG
  refine ⟨A + B, by positivity, fun g hg hgG L hL => ?_⟩
  have hK := (tfim_thermalCriticalCoupling_pos hg).le
  exact ⟨(ha g hg hgG _ hK L (by omega)).2.trans (le_add_of_nonneg_right hB.le),
    (hb g hg hgG _ hK le_rfl L hL).2.trans (le_add_of_nonneg_left hA)⟩

/-- The x-twist of a square divided by the original finite TFIM trace. -/
theorem exp_neg_thermalSeamLoss_square {L : ℕ} (hL : 3 ≤ L) (K g : ℝ) (hg : 0 ≤ g) :
    Real.exp (-thermalSeamLoss K g K L L) =
      partitionFunction (graphTFIM (cylinderSrc (w := L) (h := L)) cylinderDst
        (cylinderCoupling K (-K) K) g) / partitionFunction (hamiltonian L .periodic K g) := by
  rw [thermalSeamLoss, neg_sub, Real.exp_sub, thermalCylinderLogZ_swap K g K (-K) hg,
    thermalCylinderLogZ_square hL, thermalCylinderLogZ,
    Real.exp_log (partitionFunction_pos _ (graphTFIM_isHermitian _ _ _ _)),
    Real.exp_log (partitionFunction_pos _ (hamiltonian_isHermitian _ _ _ _))]

/-- Equation (I.4) for the physical signed ratio through the threshold. -/
theorem exists_uniform_thermal_twist_ratio_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    {G : ℝ} (hG : 0 ≤ G) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℝ, 0 ≤ g → g ≤ G → ∀ K : ℝ,
      0 ≤ K → K ≤ tfimThermalCriticalCoupling g → ∀ L : ℕ, 3 ≤ L →
        c ≤ partitionFunction (graphTFIM (cylinderSrc (w := L) (h := L)) cylinderDst
          (cylinderCoupling K (-K) K) g) / partitionFunction (hamiltonian L .periodic K g) := by
  obtain ⟨C, _, h⟩ := exists_uniform_thermalSeamLoss_of_inputs hBG hG
  refine ⟨Real.exp (-C), Real.exp_pos _, fun g hg hgG K hK hk L hL => ?_⟩
  rw [← exp_neg_thermalSeamLoss_square hL K g hg, Real.exp_le_exp, neg_le_neg_iff]
  exact (h g hg hgG K hK hk L hL).2

theorem thermalSeamLoss_nonneg {K g X : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) (hX : 0 ≤ X)
    (w h : ℕ) : 0 ≤ thermalSeamLoss K g X w h := by
  refine le_at_field (g := g) continuous_const (thermalSeamLoss_continuous K X w h)
    fun u hu _ => ?_
  exact ge_of_tendsto' (seamLoss_tendsto K u X (hg.trans_lt hu) w h)
    fun M => seamLoss_nonneg hK (hg.trans_lt hu) hX M w h

/-- The physical form of (I.9) with the pulled-back transverse seam. -/
theorem thermalSeamLoss_transverse_ratio (K g : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hK : 0 ≤ K) (hg : 0 ≤ g) :
    let D := Real.exp (-thermalSeamLoss K g K n n)
    let R := Real.exp (thermalCylinderLogZ K g K K (n+n) n) /
      Real.exp (thermalCylinderLogZ K g K K n n) ^ 2
    D ≤ R ∧ R * (1 - Real.exp (-thermalSeamLoss K g K (n+n) n)) ≤ 1 - D ^ 2 := by
  let D := fun u => Real.exp (-thermalSeamLoss K u K n n)
  let T := fun u => Real.exp (-thermalSeamLoss K u K (n+n) n)
  let R := fun u => Real.exp (thermalCylinderLogZ K u K K (n+n) n) /
    Real.exp (thermalCylinderLogZ K u K K n n) ^ 2
  have hd : Continuous D := (thermalSeamLoss_continuous K K n n).neg.rexp
  have ht : Continuous T := (thermalSeamLoss_continuous K K (n+n) n).neg.rexp
  have hr : Continuous R := (thermalCylinderLogZ_continuous K K K (n+n) n).rexp.div
    ((thermalCylinderLogZ_continuous K K K n n).rexp.pow 2)
    (fun _ => pow_ne_zero _ (Real.exp_ne_zero _))
  have he (u : ℝ) (hu : g < u) :
      D u ≤ R u ∧ R u * (1 - T u) ≤ 1 - D u ^ 2 := by
    have hu₀ := hg.trans_lt hu
    have hd' := (seamLoss_tendsto K u K hu₀ n n).neg.rexp
    have ht' := (seamLoss_tendsto K u K hu₀ (n+n) n).neg.rexp
    have hr' := cylinderLogZ_double_ratio_tendsto K u K K hu₀ n n
    exact ⟨le_of_tendsto_of_tendsto' hd' hr'
        (fun M => (seamLoss_transverse_ratio K u M hn hK hu₀).1),
      le_of_tendsto_of_tendsto' (hr'.mul (ht'.const_sub 1)) ((hd'.pow 2).const_sub 1)
        (fun M => (seamLoss_transverse_ratio K u M hn hK hu₀).2)⟩
  exact ⟨le_at_field (g := g) hd hr (fun u hu _ => (he u hu).1),
    le_at_field (g := g) (hr.mul (continuous_const.sub ht))
      (continuous_const.sub (hd.pow 2)) (fun u hu _ => (he u hu).2)⟩

/-- Equation (I.10) for the thermal trace, with both denominators explicit. -/
theorem thermalSeamLoss_transverse_chain (K g : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hK : 0 ≤ K) (hg : 0 ≤ g) :
    let D := Real.exp (-thermalSeamLoss K g K n n)
    let R := Real.exp (thermalCylinderLogZ K g K K (n+n) n) /
      Real.exp (thermalCylinderLogZ K g K K n n) ^ 2
    1 - Real.exp (-thermalSeamLoss K g K (n+n) n) ≤ (1 - D ^ 2) / R ∧
      (1 - D ^ 2) / R ≤ 2 * (1 - D) / D := by
  intro D R
  obtain ⟨hDR, h⟩ := thermalSeamLoss_transverse_ratio K g hn hK hg
  have hD : 0 < D := Real.exp_pos _
  have hR : 0 < R := hD.trans_le hDR
  have hd : D ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (thermalSeamLoss_nonneg hK hg hK n n))
  refine ⟨(le_div_iff₀' hR).mpr h, div_le_div₀ ?_ ?_ hD hDR⟩
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr hd)
  · linarith only [sq_nonneg (1 - D)]

end TFIMCKG
