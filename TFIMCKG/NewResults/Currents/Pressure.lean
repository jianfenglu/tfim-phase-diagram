module

public import TFIMCKG.NewResults.Currents.Span
public import TFIMCKG.NewResults.Currents.Axes
public import TFIMCKG.NewResults.Currents.DoubleGrid
public import TFIMCKG.NewResults.Currents.Period
public import TFIMCKG.NewResults.Transfer.Square

/-!
# A uniform bound on the square defect

I.3.2, pp. 110–111, L4606–4617. Apply the three-cover lower bound
twice on the original mesh. In the second step the grid has twice
as many rods, with the same interactions on the tilted quotient.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open SpatialGrid

def diamondLogZ (K g : ℝ) (M L : ℕ) :=
  fieldLogZ (graphFKSrc src) (graphFKDst (diamond L).dst)
    (graphFKCoupling M (fun _ => K) g) 0

theorem square_fieldLogZ (K g : ℝ) (M L : ℕ) :
    fieldLogZ (graphFKSrc src) (graphFKDst (square L).dst)
      (graphFKCoupling M (fun _ => K) g) 0 = cylinderLogZ K g K K M L L := by
  have hd : (square L).dst = cylinderDst := by funext e; cases e <;> rfl
  have he : (cylinderCoupling K K K : CylinderEdge L L → ℝ) = fun _ => K := by
    funext e
    cases e <;> simp [cylinderCoupling,axialCoupling]
  rw [hd,cylinderLogZ,he]
  rfl

variable {K g c G : ℝ}

theorem RodSuccess.doubling (hs : RodSuccess G c) (hc : 0 < c) (hc' : c ≤ 1)
    (hg : 0 < g) (hgG : g ≤ G) (hK : 0 ≤ K) (M L : ℕ) [NeZero L] :
    (2 * cylinderLogZ K g K K M L L + Real.log ((c/12)^2) ≤ diamondLogZ K g M L) ∧
    (2 * diamondLogZ K g M L + Real.log ((c/12)^2) ≤
      cylinderLogZ K g K K M (L+L) (L+L)) := by
  have h₁ := (square_periods L).diagonal hs hc hc' hg hgG
    (K := fun _ => K) (fun _ => hK) M (square_axes K g M L)
  have h₂ := (diamond_periods L).diagonal hs hc hc' hg hgG
    (K := fun _ => K) (fun _ => hK) M (diamond_axes K g M L)
  rw [square_diagonal, square_fieldLogZ] at h₁
  rw [diamond_diagonal, square_fieldLogZ] at h₂
  exact ⟨h₁,h₂⟩

theorem square_doubling_reverse (hK : 0 ≤ K) (g : ℝ) (M L : ℕ) (hL : 1 ≤ L) :
    Real.exp (cylinderLogZ K g K K M (L+L) (L+L)) ≤
      Real.exp (cylinderLogZ K g K K M (L+L) L)^2 ∧
    Real.exp (cylinderLogZ K g K K M (L+L) L)^2 ≤
      Real.exp (cylinderLogZ K g K K M L L)^4 := by
  have h (h : ℕ) :
      cylinderLogZ K g K K M (L+L) h ≤ 2 * cylinderLogZ K g K K M L h := by
    have he := cylinderLogZ_le_of_le hK g K M h hL (Nat.le_add_right L L)
    rw [Nat.cast_add] at he
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (L:ℝ))).mp
    linarith only [he]
  have hd := h (L+L)
  rw [cylinderLogZ_swap K g K K M L (L+L)] at hd
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, Real.exp_le_exp]
  norm_num
  exact ⟨hd,by linarith only [h L]⟩

/-- The products in the two diagonal lifts and their composition,
with precisely the same factor for each lift. -/
theorem exists_mesh_doubling (hG : 0 ≤ G) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ g : ℝ, 0 < g → g ≤ G → ∀ K : ℝ, 0 ≤ K →
      ∀ M L : ℕ, 1 ≤ L →
      b * Real.exp (cylinderLogZ K g K K M L L)^2 ≤ Real.exp (diamondLogZ K g M L) ∧
      b^3 * Real.exp (cylinderLogZ K g K K M L L)^4 ≤ b * Real.exp (diamondLogZ K g M L)^2 ∧
      b * Real.exp (diamondLogZ K g M L)^2 ≤
        Real.exp (cylinderLogZ K g K K M (L+L) (L+L)) := by
  obtain ⟨c,hc,hc',hs⟩ := exists_rodSuccess hG
  let b := (c/12)^2
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  refine ⟨b,hb,hb',fun g hg hgG K hK M L hL => ?_⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨h₁,h₂⟩ := hs.doubling hc hc' hg hgG hK M L
  have h {x y : ℝ} (he : 2*x + Real.log b ≤ y) :
      b * Real.exp x ^ 2 ≤ Real.exp y := by
    rw [← Real.exp_le_exp,Real.exp_add,Real.exp_log hb,two_mul,Real.exp_add,← sq,mul_comm] at he
    exact he
  refine ⟨h h₁,?_,h h₂⟩
  exact (show b^3 * Real.exp (cylinderLogZ K g K K M L L)^4 =
    b * (b * Real.exp (cylinderLogZ K g K K M L L)^2)^2 by ring).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h h₁) 2) hb.le)

/-- Counting measure on each time circle. A multiplicative factor
per rod cancels identically from this defect. -/
theorem exists_uniform_squareDefect (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ, 0 < g → g ≤ G → ∀ K : ℝ, 0 ≤ K →
      ∀ M L : ℕ, 1 ≤ L → 0 ≤ squareDefect K g M L ∧ squareDefect K g M L ≤ C := by
  obtain ⟨b,hb,hb',hd⟩ := exists_mesh_doubling hG
  refine ⟨-(3 * Real.log b), neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num) (Real.log_nonpos hb.le hb')), fun g hg hgG K hK M L hL =>
      ⟨squareDefect_nonneg hK g M hL,?_⟩⟩
  obtain ⟨_,h₁,h₂⟩ := hd g hg hgG K hK M L hL
  have h := Real.log_le_log (by positivity) (h₁.trans h₂)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_exp, Real.log_exp] at h
  unfold squareDefect
  norm_num at h
  linarith only [h]

end TFIMCKG
