module

public import TFIMCKG.NewResults.Walls.Order
public import TFIMCKG.DisorderedDSSSimpleGraph
import TFIMCKG.MagneticCenter
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Two ghosts and extremal face fields

Appendix K.4.1, pp. 150–151, L5656–5658. Summing the physical spins
leaves four weights. Compensating *both* ghost fields centers both spins,
so the finite DSS covariance bound compares the effective couplings.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {V E : Type}

/-- Add a left (`false`) and right (`true`) ghost, each with an edge to every site. -/
def wallGhostSrc (src : E → V) : E ⊕ V ⊕ V → V ⊕ Bool :=
  Sum.elim (Sum.inl ∘ src) (Sum.elim (fun _ => .inr false) (fun _ => .inr true))

/-- Destinations of the original edges and the two sets of incident ghost edges. -/
def wallGhostDst (dst : E → V) : E ⊕ V ⊕ V → V ⊕ Bool :=
  Sum.elim (Sum.inl ∘ dst) (Sum.elim Sum.inl Sum.inl)

/-- Keep every original coupling and attach the two face profiles. -/
def wallGhostCoupling (J : E → ℝ) (a d : V → ℝ) : E ⊕ V ⊕ V → ℝ :=
  Sum.elim J (Sum.elim a d)

/-- Signed physical field with independent fields on the left and right ghosts. -/
def wallGhostField (b : V → ℝ) (x y : ℝ) : V ⊕ Bool → ℝ :=
  Sum.elim b (fun s => if s then y else x)

theorem wallGhostCoupling_nonneg {J : E → ℝ} {a d : V → ℝ}
    (hJ : ∀ e, 0 ≤ J e) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    ∀ e, 0 ≤ wallGhostCoupling J a d e := by
  rintro (e | v | v)
  · exact hJ e
  · exact ha v
  · exact hd v

variable [Fintype V] [DecidableEq V] [Fintype E]
variable (src dst : E → V) (J : E → ℝ)

/-- Reversing every spin preserves the edge energy and negates every field. -/
theorem fieldLogZ_neg (h : V → ℝ) :
    fieldLogZ src dst J (-h) = fieldLogZ src dst J h := by
  unfold fieldLogZ
  congr 1
  refine Fintype.sum_equiv (spinReverse V) _ _ fun σ => ?_
  simp only [disorderedIsingWeight, fkSpinWeight, spinReverse_apply, spin_not,
    Pi.neg_apply, neg_mul, mul_neg, neg_neg]

omit [DecidableEq V] in
private theorem wallGhost_weight (b a d : V → ℝ) (x y : ℝ)
    (σ : SpinConfig V) (r : SpinConfig Bool) :
    disorderedIsingWeight (wallGhostSrc src) (wallGhostDst dst)
        (wallGhostCoupling J a d) (wallGhostField b x y) (Sum.elim σ r) =
      disorderedIsingWeight src dst J (b + spin (r false) • a + spin (r true) • d) σ *
        Real.exp (x * spin (r false) + y * spin (r true)) := by
  unfold disorderedIsingWeight fkSpinWeight
  simp only [← Real.exp_sum, ← Real.exp_add, Fintype.sum_sum_type, Fintype.sum_bool,
    wallGhostSrc, wallGhostDst, wallGhostCoupling, wallGhostField,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Bool.false_eq_true, ite_false, ite_true,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (spin (r false)), mul_comm (spin (r true)),
    add_mul, Finset.sum_add_distrib]
  congr 1
  abel

private theorem wallGhost_sum (b a d : V → ℝ) (x y : ℝ) (q : Bool → Bool → ℝ) :
    (∑ σ, disorderedIsingWeight (wallGhostSrc src) (wallGhostDst dst)
        (wallGhostCoupling J a d) (wallGhostField b x y) σ *
          q (σ (.inr false)) (σ (.inr true))) =
      ∑ s, ∑ t, Real.exp (fieldLogZ src dst J (b + spin s • a + spin t • d) +
        (x * spin s + y * spin t)) * q s t := by
  let e := (Equiv.sumArrowEquivProdArrow V Bool Bool).trans
    ((Equiv.refl (SpinConfig V)).prodCongr (Equiv.boolArrowEquivProd Bool))
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  let r := (Equiv.boolArrowEquivProd Bool).symm (s, t)
  change (∑ σ, disorderedIsingWeight _ _ _ _ (Sum.elim σ r) * q s t) = _
  simp only [wallGhost_weight, ← Finset.sum_mul]
  rw [Real.exp_add (fieldLogZ _ _ _ _), fieldLogZ, Real.exp_log (disorderedSpinNormalized_den_pos _
    (disorderedIsingWeight_pos src dst J _))]
  rfl

private theorem wallGhost_mean (b a d : V → ℝ) (x y c k : ℝ)
    (h : ∀ s t : Bool, fieldLogZ src dst J (b + spin s • a + spin t • d) +
      (x * spin s + y * spin t) = c + k * spin s * spin t)
    (q : Bool → Bool → ℝ) :
    disorderedIsingMean (wallGhostSrc src) (wallGhostDst dst)
        (wallGhostCoupling J a d) (wallGhostField b x y)
        (fun σ => q (σ (.inr false)) (σ (.inr true))) =
      (Real.exp k * q true true + Real.exp (-k) * q true false +
        (Real.exp (-k) * q false true + Real.exp k * q false false)) /
          (2 * (Real.exp k + Real.exp (-k))) := by
  have hden := wallGhost_sum src dst J b a d x y (fun _ _ => 1)
  simp only [mul_one] at hden
  unfold disorderedIsingMean disorderedLawMean disorderedSpinNormalized
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [wallGhost_sum, hden]
  simp only [Fintype.sum_bool, h, show spin true = 1 by rfl, show spin false = -1 by rfl,
    mul_one, mul_neg, neg_neg, Real.exp_add, mul_assoc, ← mul_add]
  rw [mul_div_mul_left _ _ (Real.exp_ne_zero c)]
  congr 1
  ring

private theorem wallGhost_moments (b a d : V → ℝ) (x y c k : ℝ)
    (h : ∀ s t : Bool, fieldLogZ src dst J (b + spin s • a + spin t • d) +
      (x * spin s + y * spin t) = c + k * spin s * spin t) :
    let M := disorderedIsingMean (wallGhostSrc src) (wallGhostDst dst)
      (wallGhostCoupling J a d) (wallGhostField b x y)
    M (fun σ => spin (σ (.inr false))) = 0 ∧
      M (fun σ => spin (σ (.inr true))) = 0 ∧
      M (fun σ => spin (σ (.inr false)) * spin (σ (.inr true))) = Real.tanh k := by
  intro M
  have hm := wallGhost_mean src dst J b a d x y c k h
  have hp : spin true = 1 := rfl
  have hn : spin false = -1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine (hm (fun s _ => spin s)).trans ?_
    rw [hp, hn]
    ring
  · refine (hm (fun _ t => spin t)).trans ?_
    rw [hp, hn]
    ring
  · refine (hm (fun s t => spin s * spin t)).trans ?_
    rw [hp, hn, Real.tanh_eq, ← mul_div_mul_left (Real.exp k - Real.exp (-k)) _
      (two_ne_zero : (2 : ℝ) ≠ 0)]
    ring

/- Cancel the two linear terms in the log weights. The mixed coefficient
is unchanged by the two added fields. -/
private theorem wallGhost_cov (b a d : V → ℝ) :
    let F := fun u v => fieldLogZ src dst J (b + u + v)
    ∃ x y, disorderedIsingSpinCov (wallGhostSrc src) (wallGhostDst dst)
        (wallGhostCoupling J a d) (wallGhostField b x y) (.inr false) (.inr true) =
      Real.tanh ((F a d + F (-a) (-d) - F a (-d) - F (-a) d) / 4) := by
  intro F
  let x := (F (-a) d + F (-a) (-d) - F a d - F a (-d)) / 4
  let y := (F a (-d) + F (-a) (-d) - F a d - F (-a) d) / 4
  let c := (F a d + F a (-d) + F (-a) d + F (-a) (-d)) / 4
  let k := (F a d + F (-a) (-d) - F a (-d) - F (-a) d) / 4
  have h (s t : Bool) : fieldLogZ src dst J (b + spin s • a + spin t • d) +
      (x * spin s + y * spin t) = c + k * spin s * spin t := by
    cases s <;> cases t <;>
      simp only [show spin true = 1 by rfl, show spin false = -1 by rfl,
        one_smul, neg_one_smul, x, y, c, k, F] <;> ring
  obtain ⟨hl, hr, hlr⟩ := wallGhost_moments src dst J b a d x y c k h
  refine ⟨x, y, ?_⟩
  unfold disorderedIsingSpinCov disorderedLawCov
  unfold disorderedIsingMean at hl hr hlr
  rw [hl, hr, hlr, zero_mul, sub_zero]

/-- With no background field, the extremal difference is twice the wall cost. -/
theorem fieldLogZ_zero_extremes_eq (a d : V → ℝ) :
    let F := fun u v => fieldLogZ src dst J (0 + u + v)
    F a d + F (-a) (-d) - F a (-d) - F (-a) d =
      2 * (fieldLogZ src dst J (a + d) - fieldLogZ src dst J (a + -d)) := by
  intro F
  have h := fieldLogZ_neg src dst J (a + -d)
  rw [neg_add, neg_neg] at h
  simp only [F, zero_add, ← neg_add, fieldLogZ_neg, h]
  ring

/-- The correlation of the two free ghosts equals the hyperbolic tangent
of half the neutral wall cost. This identity requires no coupling signs. -/
theorem disorderedIsingZeroTwoPoint_wallGhost (a d : V → ℝ) :
    disorderedIsingZeroTwoPoint (wallGhostSrc src) (wallGhostDst dst)
        (wallGhostCoupling J a d) (.inr false) (.inr true) =
      Real.tanh ((fieldLogZ src dst J (a + d) - fieldLogZ src dst J (a + -d)) / 2) := by
  let A := fieldLogZ src dst J (a + d)
  let B := fieldLogZ src dst J (a + -d)
  have h (s t : Bool) : fieldLogZ src dst J (0 + spin s • a + spin t • d) +
      (0 * spin s + 0 * spin t) = (A + B) / 2 + (A - B) / 2 * spin s * spin t := by
    have hneg := fieldLogZ_neg src dst J (a + -d)
    rw [neg_add, neg_neg] at hneg
    cases s <;> cases t <;>
      simp only [show spin true = 1 by rfl, show spin false = -1 by rfl, one_smul, neg_one_smul,
        A, B, zero_add, zero_mul, ← neg_add, fieldLogZ_neg, hneg] <;> ring
  have hzero : wallGhostField (0 : V → ℝ) 0 0 = fun _ => 0 := by
    funext v
    rcases v with v | (_ | _) <;> rfl
  have hm := (wallGhost_moments src dst J 0 a d 0 0 _ _ h).2.2
  rw [hzero] at hm
  exact hm

/-- The extremal face difference at arbitrary background is bounded by
the corresponding difference at zero background, by single-site DSS. -/
theorem fieldLogZ_extremes_le_zero (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (src dst : E → V) (J : E → ℝ) (b a d : V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    let F := fun c u v => fieldLogZ src dst J (c + u + v)
    F b a d + F b (-a) (-d) - F b a (-d) - F b (-a) d ≤
      F 0 a d + F 0 (-a) (-d) - F 0 a (-d) - F 0 (-a) d := by
  intro F
  obtain ⟨x, y, hxy⟩ := wallGhost_cov src dst J b a d
  have hcmp := disorderedFiniteDSS_of_standard_single_site hDSS (V ⊕ Bool) (E ⊕ V ⊕ V)
    (wallGhostSrc src) (wallGhostDst dst) (wallGhostCoupling J a d)
    (wallGhostCoupling_nonneg hJ ha hd) (wallGhostField b x y) (.inr false) (.inr true)
  rw [hxy, disorderedIsingZeroTwoPoint_wallGhost] at hcmp
  have h := Real.artanh_le_artanh (Real.neg_one_lt_tanh _) (Real.tanh_lt_one _) hcmp
  rw [Real.artanh_tanh, Real.artanh_tanh] at h
  dsimp only [F]
  rw [fieldLogZ_zero_extremes_eq]
  linarith only [h]

end TFIMCKG
