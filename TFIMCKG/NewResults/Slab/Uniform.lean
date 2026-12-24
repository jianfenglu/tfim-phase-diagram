module

public import TFIMCKG.NewResults.Slab.Lower
public import TFIMCKG.NewResults.Slab.Upper
public import TFIMCKG.NewResults.Slab.Average

/-!
# Uniform bond-response comparison on the physical time circle

For contacts on the same column, the number of admissible ordered
cuts pays one factor of distance. A second factor of the mesh length
comes from the choice of target time. These cancel the two jump
weights, up to a constant depending only on the transverse field.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L M r : ℕ} {b : Boundary} {i j : Site L} {K g : ℝ}
    {u : Fin (M+1) → ℝ} {T : Finset (Fin (M+1))}

def slabLocalFloor (K g : ℝ) : ℝ :=
  min (Real.exp (-2*g)^2 / 2)
    (((2*g) / Real.cosh (2*g)) / 64 * (Real.exp (-2*g) * slabBridgeFloor K g))

theorem slabLocalFloor_pos (hK : 0 < K) (hg : 0 < g) :
    0 < slabLocalFloor K g := by
  have := slabBridgeFloor_pos hK g
  have hc := Real.cosh_pos (2*g)
  unfold slabLocalFloor
  positivity

private theorem slabLocalFloor_same (hM : M+1 = 8*r) (hK : 0 < K) (hg : 0 < g) (d : ℕ) :
    (↑(M+1 : ℕ) : ℝ) * (slabJumpRate M g * d) * slabLocalFloor K g ≤
    (r:ℝ) * d * (slabJumpRate M g ^ 2 * (r * (Real.exp (-2*g) * slabBridgeFloor K g))) := by
  have hp := slabJumpRate_pos M hg
  have hb := slabBridgeFloor_pos hK g
  have hf : slabLocalFloor K g ≤
      ((↑(M+1 : ℕ) : ℝ) * slabJumpRate M g) / 64 * (Real.exp (-2*g) * slabBridgeFloor K g) := by
    refine (min_le_right _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (slabJumpRate_lower M hg) (by norm_num)) (by positivity)
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_
  rw [show (↑(M+1 : ℕ) : ℝ) = 8 * r by exact_mod_cast hM]
  ring

theorem slabLocalFloor_le_painted (e : ↥(bonds L b)) (he : SlabEnds e i j) (hij : i ≠ j)
    (hM : M+1 = 8*r) (hr : 0 < r) (hg : 0 < g) (hK : 0 < K)
    (hu : ∀ t, u t ∈ Set.Icc (K/2) K) (hT : 4*r ≤ T.card)
    (c : SpinConfig (FKTrotterVertex L M)) (h : Bool) (a z : FKTrotterVertex L M)
    (ha : a ∉ slabExterior i j) (hz : z ∉ slabExterior i j) :
    (↑(M+1 : ℕ) : ℝ) *
      (if a.1 = z.1 then slabJumpRate M g * (slabDist a.2 z.2 : ℝ) else 1) *
        slabLocalFloor K g ≤
    slabPaintedSum i j (slabCycleCoupling (b := b) g u) T (slabJumpRate M g) c h a z := by
  have hq := slabJumpRate_pos M hg
  have hs := slabLocalFloor_same hM hK hg (slabDist a.2 z.2)
  have hd : (↑(M+1 : ℕ) : ℝ) * slabLocalFloor K g ≤
      (↑(M+1 : ℕ) : ℝ) * (Real.exp (-2*g)^2 / 2) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
  have ha' : a.1 = i ∨ a.1 = j := by by_contra! hn; exact ha hn
  have hz' : z.1 = i ∨ z.1 = j := by by_contra! hn; exact hz hn
  rcases a with ⟨x,t⟩
  rcases z with ⟨y,w⟩
  dsimp only at ha' hz' hs ⊢
  rcases ha' with rfl | rfl <;> rcases hz' with rfl | rfl
  · rw [ite_eq_left rfl]
    exact hs.trans (slabPaintedSum_same e he hij hM hr hg hK hu hT hq c h t w)
  · rw [ite_eq_right hij, mul_one]
    exact hd.trans (slabPaintedSum_different hij b hM hg hK hu hT hq c h t w)
  · rw [ite_eq_right hij.symm, mul_one, ← slabPaintedSum_swap hij]
    exact hd.trans (slabPaintedSum_different hij.symm b hM hg hK hu hT hq c h t w)
  · rw [ite_eq_left rfl, ← slabPaintedSum_swap hij]
    exact hs.trans (slabPaintedSum_same e he.symm hij.symm hM hr hg hK hu hT hq c h t w)

theorem slabLocalBound (hK : 0 < K) (hg : 0 < g) : SlabLocalBound K g := by
  have hf := slabLocalFloor_pos hK hg
  let B := (2 * Real.exp (4*g))^2
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B / slabLocalFloor K g,div_pos hb hf,?_⟩
  intro L M r hr hM b u hu T hT e i j he hij c h a z ha hz
  refine (mul_sum_slabTraceMass_mul_ite_slabPaint_le hg hij c h a z ha hz).trans ?_
  have hl := slabLocalFloor_le_painted e he hij hM hr hg hK hu hT c h a z ha hz
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (div_pos hb hf).le)
  unfold B
  field_simp

/-- The finite comparison requires neither BG nor DSS. -/
theorem slabResponseBound (hK : 0 < K) (hg : 0 < g) : SlabResponseBound K g :=
  (slabLocalBound hK hg).response hK.le hg

end TFIMCKG
