module

public import TFIMCKG.NewResults.Transfer.Seam
public import TFIMCKG.NewResults.Transfer.Excess
public import TFIMCKG.NewResults.Transfer.Estimate

/-!
# Finite pressure from the transverse twist

K.3.1 (K.6). The same slope works at every height. Each nonnegative
field choice contributes a log trace remainder between zero and the
loss on twisting the zero-field strip. The upper and lower bounds
on the slope follow by testing all integer heights on that mesh.
-/

public section
namespace TFIMCKG

variable {K g : ℝ} {w h M : ℕ}

private theorem exists_row_slope (hK : 0 ≤ K) (hg : 0 < g) (M w : ℕ)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    ∃ (l : ℝ) (e : ℕ → ℝ), Antitone e ∧ ∀ h : ℕ, 3 ≤ h →
      0 ≤ e h ∧ e h ≤ seamLoss K g 0 M w h ∧
      stripLogZ .periodic K g M w h a r =
        h * l + e h - Real.log (Fintype.card (CylinderVertex w h → SlabTrace M) : ℝ) := by
  obtain ⟨S⟩ := exists_columnSpectrum hK (rowEnergy (w := w) (M := M) K g a r)
  refine ⟨Real.log S.root, S.excess, S.excess_antitone, fun h hh =>
    ⟨S.excess_nonneg h, (S.excess_le_doubling (by omega : 1 ≤ h)).trans
      (row_cover_le_seamLoss hK hg (by omega) M w ha hr), ?_⟩⟩
  rw [stripLogZ_eq_fieldLogZ .periodic (fun _ => hh)]
  change fieldLogZ _ _ (graphFKCoupling M (cylinderCoupling K 0 K) g) _ - _ = _
  rw [fieldLogZ_eq_log_trace_rowEnergy (by omega : 1 ≤ h), S.log_trace (by omega : 1 ≤ h)]

private theorem slope_nonpos {x A : ℝ} (hx : ∀ n : ℕ, 3 ≤ n → n * x ≤ A) :
    x ≤ 0 := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (A / x)
  have he := hx (n+3) (by omega)
  push_cast at he
  linarith only [(div_lt_iff₀ h).mp hn, he, h]

theorem exists_stripInteraction_slope (hK : 0 ≤ K) (hg : 0 < g) (M : ℕ) (hw : 1 ≤ w) :
    ∃ ξ : ℝ, (0 ≤ ξ ∧ ξ ≤ K) ∧ ∀ h : ℕ, 3 ≤ h →
      |stripInteraction K g M w h - h * ξ| ≤ 2 * seamLoss K g 0 M w h := by
  obtain ⟨a,A,hA,u⟩ := exists_row_slope hK hg M w zero_le_one zero_le_one
  obtain ⟨b,B,hB,v⟩ := exists_row_slope hK hg M w le_rfl le_rfl
  obtain ⟨c,D,hD,z⟩ := exists_row_slope hK hg M w zero_le_one le_rfl
  let ξ := a + b - 2*c
  have he (n : ℕ) (hn : 3 ≤ n) :
      stripInteraction K g M w n - n * ξ = A n + B n - 2 * D n := by
    rw [stripInteraction, (u n hn).2.2, (v n hn).2.2, (z n hn).2.2]
    dsimp [ξ]
    ring
  refine ⟨ξ, ⟨neg_nonpos.mp (slope_nonpos (A := A 3 + B 3) ?_),
    sub_nonpos.mp (slope_nonpos (A := 2 * D 3) ?_)⟩, ?_⟩
  · intro n hn
    linarith only [he n hn,hA hn,hB hn,(z n hn).1,(stripInteraction_bounds hK hg hn M w).1]
  · intro n hn
    linarith only [he n hn,hD hn,(u n hn).1,(v n hn).1,(stripInteraction_bounds hK hg hn M w).2,
      stripWall_le hK g .periodic (fun _ => hn) M hw]
  · intro n hn
    rw [he n hn, abs_le]
    constructor
    · linarith only [(u n hn).1,(v n hn).1,(z n hn).2.1]
    · linarith only [(u n hn).2.1,(v n hn).2.1,(z n hn).1]

theorem stripSlopes_of_seamLoss {C : ℝ} {L H : ℕ} (hK : 0 ≤ K) (hg : 0 < g)
    (hb : ∀ h, 3 ≤ h → H ≤ h → h ≤ L → ∀ w, 1 ≤ w → w ≤ L →
      seamLoss K g 0 M w h ≤ C * (1 + (w : ℝ) / h)) :
    StripSlopes K g M L H (2*C) := by
  have hex (w : ℕ) : ∃ ξ : ℝ, 1 ≤ w → (0 ≤ ξ ∧ ξ ≤ K) ∧
      ∀ h : ℕ, 3 ≤ h → |stripInteraction K g M w h - h * ξ| ≤ 2 * seamLoss K g 0 M w h := by
    by_cases hw : 1 ≤ w
    · obtain ⟨z,hz⟩ := exists_stripInteraction_slope hK hg M hw
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (hw h).elim⟩
  choose ξ hξ using hex
  refine ⟨ξ, fun w hw _ => (hξ w hw).1, fun h hh hH hhL w hw hwL => ?_⟩
  rw [mul_assoc]
  exact ((hξ w hw).2 h hh).trans (mul_le_mul_of_nonneg_left
    (hb h hh hH hhL w hw hwL) (by norm_num))

end TFIMCKG
