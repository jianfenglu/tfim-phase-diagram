module
public import TFIMCKG.Unconditional.Agreement.BridgeMean

/-! In squares, the uniform pressure comparison has a vanishing error
when normalized by the square of the radius plus one. -/
@[expose] public noncomputable section
namespace TFIMCKG.Agreement
open scoped Classical BigOperators

/-- The area denominator uses radius plus one so the empty bond graph is allowed. -/
def density (R M : ℕ) (P : Set (Site (2*R+1))) (K g : ℝ) : ℝ :=
  meshBridgeMean M (@orderedRectBondSrc (2*R) (2*R)) orderedRectBondDst
    (Prod.fst ⁻¹' P) K g / ((R:ℝ)+1)^2

private theorem card_edges (R : ℕ) :
    (Fintype.card (OrderedRectBond (2*R) (2*R)) : ℝ) ≤ 8 * ((R:ℝ)+1)^2 := by
  simp only [OrderedRectBond, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linarith [Nat.cast_nonneg (α := ℝ) R]

theorem density_mem (R M : ℕ) (P : Set (Site (2*R+1))) {K g : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) : density R M P K g ∈ Set.Icc 0 (16*K) := by
  have h := meshBridgeMean_mem M (@orderedRectBondSrc (2*R) (2*R)) orderedRectBondDst P hK hg
  refine ⟨div_nonneg h.1 (by positivity), (div_le_iff₀ (by positivity)).mpr (h.2.trans ?_)⟩
  exact (mul_le_mul_of_nonneg_right (card_edges R) (by positivity : 0 ≤ 2*K)).trans_eq (by ring)

theorem density_mono (R M : ℕ) (P : Set (Site (2*R+1))) {K g : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) : density R M ∅ K g ≤ density R M P K g := by
  unfold density
  rw [meshBridgeMean_eq_sum, meshBridgeMean_eq_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    meshEdge_le _ _ _ P hK hg _) (by positivity)

theorem boundary_exit (R : ℕ) :
    (↑(Finset.univ.image (criticalExitInner R)) : Set (Site (2*R+1))) =
    {x | criticalBoxBoundary R x} := by
  ext x
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i,rfl⟩
    exact criticalExitInner_on_boundary R i
  · rcases x with ⟨x,y⟩
    rintro (hx|hx|hy|hy)
    · have : x = 0 := Fin.ext hx
      exact ⟨(0,y), by rw [this]; rfl⟩
    · have : x = Fin.last (2*R) := Fin.ext hx
      exact ⟨(1,y), by rw [this]; rfl⟩
    · have : y = 0 := Fin.ext hy
      exact ⟨(2,x), by rw [this]; rfl⟩
    · have : y = Fin.last (2*R) := Fin.ext hy
      exact ⟨(3,x), by rw [this]; rfl⟩

private theorem area_error (R : ℕ) {x C z b : ℝ} (hC : 0 ≤ C) (hz : 0 < z)
    (hb : b ≤ 8*((R:ℝ)+1)) (hx : x ≤ C * b / z) :
    x / ((R:ℝ)+1)^2 ≤ (8*C/z) / ((R:ℝ)+1) := by
  have h := hx.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC) hz.le)
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ ((R:ℝ)+1)^2)).trans_eq ?_
  field_simp

theorem density_sub_le (R M : ℕ) {K L g : ℝ} (hK : 0 < K) (h : K < L) (hg : 0 < g) :
    density R M {x | criticalBoxBoundary R x} K g - density R M ∅ L g ≤
      (8*(Real.log 2 + 2*g)/(Real.log L - Real.log K)) / ((R:ℝ)+1) := by
  let P := Finset.univ.image (criticalExitInner R)
  have hb : (P.card : ℝ) ≤ 8*((R:ℝ)+1) := by
    refine le_trans ?_ (criticalFace_budget R)
    exact_mod_cast (show P.card ≤ Fintype.card (CriticalSquareExit R) from
      Finset.card_image_le.trans_eq Finset.card_univ)
  unfold density
  rw [← boundary_exit, Set.preimage_empty, ← sub_div]
  exact area_error R (by positivity) (sub_pos.mpr (Real.log_lt_log hK h)) hb
    (meshBridgeMean_sub_le M _ _ P hK h hg)

end TFIMCKG.Agreement
