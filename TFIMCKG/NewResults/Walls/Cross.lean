module

public import TFIMCKG.NewResults.Walls.Ghost
public import TFIMCKG.NewResults.Walls.Pin

/-!
# Finite wall costs and arbitrary pinned histories

Appendix K.4.1–2, L5648–5662. The comparison applies to a general
finite graph. Neither the geometry of the overlap nor the signs of the
background enter the neutral two-face cost.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- Neutral log ratio for equal and opposite face orientations. -/
def neutralWallCost (src dst : E → V) (J : E → ℝ) (a d : V → ℝ) :=
  fieldLogZ src dst J (a + d) - fieldLogZ src dst J (a + -d)

/-- Finite (K.11). Face profiles may vary in sign at every site. -/
theorem fieldLogZ_cross_le (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (src dst : E → V) (J : E → ℝ) (b a d : V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (ha : 0 ≤ a) (hd : 0 ≤ d) {u u' v v' : V → ℝ}
    (hu : u ∈ Set.Icc (-a) a) (hu' : u' ∈ Set.Icc (-a) a)
    (hv : v ∈ Set.Icc (-d) d) (hv' : v' ∈ Set.Icc (-d) d) :
    let F := fun x y => fieldLogZ src dst J (b + x + y)
    |F u v + F u' v' - F u v' - F u' v| ≤ 2 * neutralWallCost src dst J a d := by
  exact (fieldLogZ_cross_le_extremes src dst J b a d hJ ha hd hu hu' hv hv').trans
    ((fieldLogZ_extremes_le_zero hDSS src dst J b a d hJ ha hd).trans_eq
      (fieldLogZ_zero_extremes_eq src dst J a d))

/-- The neutral wall of the induced graph on the overlap D. Each face
gets exactly the coupling between that face and the interior. -/
def overlapWallCost (src dst : E → V) (J : E → ℝ) (D U W : Finset V) :=
  neutralWallCost (disorderedFreeSrc D src dst) (disorderedFreeDst D src dst)
    (fun e => J e.val) (wallFace src dst J D U) (wallFace src dst J D W)

private theorem wall_corner_cancel {a b c d e f g h t : ℝ} (hcd : a + b = c + d) :
    t + (a+e) + (t + (b+f)) - (t + (c+h)) - (t + (d+g)) = e + f - g - h := by
  linarith only [hcd]

theorem log_blockPartition_exchange_le (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (src dst : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (D U W : Finset V)
    (hd : Disjoint U W)
    (hsep : ∀ e, (src e ∈ U → dst e ∉ W) ∧ (dst e ∈ U → src e ∉ W))
    (p q : SpinConfig V) (he : ∀ x, x ∉ D → x ∉ U → x ∉ W → p x = q x) :
    let A (x : SpinConfig V) := Real.log (blockPartition (disorderedIsingWeight src dst J 0) D x)
    |A p + A q - A (U.piecewise q p) - A (U.piecewise p q)| ≤
      2 * overlapWallCost src dst J D U W := by
  intro A
  have hc := disorderedPinnedConstant_exchange src dst J D hsep he
  let B := wallBackground src dst J D U W p
  let F (x y : SpinConfig V) := fieldLogZ (disorderedFreeSrc D src dst)
    (disorderedFreeDst D src dst) (fun e => J e.val)
    (B + wallProfile src dst J D U x + wallProfile src dst J D W y)
  have h (x y z : SpinConfig V) (h₀ : ∀ i, i ∉ D → i ∉ U → i ∉ W → p i = z i)
      (h₁ : ∀ i ∈ U, z i = x i) (h₂ : ∀ i ∈ W, z i = y i) :
      A z = Real.log (Fintype.card (SpinConfig (SpinOutside D)) : ℝ) +
        (disorderedPinnedConstant D src dst J 0 z + F x y) := by
    dsimp only [A,F,B]
    rw [log_blockPartition_ising, disorderedPinnedField_split src dst J D hd,
      ← wallBackground_eq src dst J D h₀, wallProfile_congr src dst J D h₁,
      wallProfile_congr src dst J D h₂]
  have hq : |F p p + F q q - F p q - F q p| ≤ 2 * overlapWallCost src dst J D U W :=
    fieldLogZ_cross_le hDSS (disorderedFreeSrc D src dst) (disorderedFreeDst D src dst)
      (fun e => J e.val) B (wallFace src dst J D U) (wallFace src dst J D W) (fun e => hJ e.val)
      (wallFace_nonneg src dst J D hJ U) (wallFace_nonneg src dst J D hJ W)
      (wallProfile_bounds src dst J D hJ U p) (wallProfile_bounds src dst J D hJ U q)
      (wallProfile_bounds src dst J D hJ W p) (wallProfile_bounds src dst J D hJ W q)
  refine le_trans (le_of_eq (congrArg abs ?_)) hq
  have hpp := h p p p (by intros; rfl) (by intros; rfl) (by intros; rfl)
  have hqq := h q q q he (by intros; rfl) (by intros; rfl)
  have hqp := h q p (U.piecewise q p) (by intro i _ hi _; simp [hi]) (by intro i hi; simp [hi])
      (by intro i hi; simp [Finset.disjoint_right.mp hd hi])
  have hpq := h p q (U.piecewise p q) (by intro i hi hu hw; simp [hu,he i hi hu hw])
      (by intro i hi; simp [hi]) (by intro i hi; simp [Finset.disjoint_right.mp hd hi])
  exact (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) hpp hqq) hqp) hpq).trans
    (wall_corner_cancel hc)

theorem blockPartition_exchange_le (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (src dst : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (D U W : Finset V)
    (hd : Disjoint U W)
    (hsep : ∀ e, (src e ∈ U → dst e ∉ W) ∧ (dst e ∈ U → src e ∉ W))
    (p q : SpinConfig V) (he : ∀ x, x ∉ D → x ∉ U → x ∉ W → p x = q x)
    {C : ℝ} (hC : overlapWallCost src dst J D U W ≤ C) :
    let Z := blockPartition (disorderedIsingWeight src dst J 0) D
    Z p * Z q ≤ Real.exp (2*C) * Z (U.piecewise q p) * Z (U.piecewise p q) := by
  intro Z
  have hz (x) : 0 < Z x := blockPartition_pos (disorderedIsingWeight_pos _ _ _ _) _ _
  have h₁ := (abs_le.mp (log_blockPartition_exchange_le hDSS src dst J hJ D U W
    hd hsep p q he)).2
  have h₂ : Real.log (Z p) + Real.log (Z q) - Real.log (Z (U.piecewise q p)) -
      Real.log (Z (U.piecewise p q)) ≤ 2*C :=
    h₁.trans (mul_le_mul_of_nonneg_left hC (by norm_num))
  rw [← Real.log_le_log_iff (mul_pos (hz _) (hz _))
      (mul_pos (mul_pos (Real.exp_pos _) (hz _)) (hz _)),
    Real.log_mul (hz _).ne' (hz _).ne',
    Real.log_mul (mul_pos (Real.exp_pos _) (hz _)).ne' (hz _).ne',
    Real.log_mul (Real.exp_pos _).ne' (hz _).ne',Real.log_exp]
  linarith only [h₂]

end TFIMCKG
