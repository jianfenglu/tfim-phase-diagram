module

public import TFIMCKG.NewResults.Currents.Trials
public import TFIMCKG.NewResults.Currents.Contact
public import TFIMCKG.NewResults.Currents.Diagonal

/-!
# Uniform three-cover estimate

Appendix I.2.3 and I.3.2, L4572–4574 and L4606–4611. The same
constant works on all finite grids with two binary periods, for all
nonnegative spatial couplings and a bounded range of fields.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {G g c : ℝ}

theorem RodSuccess.of_le (hc : RodSuccess G c) (h : g ≤ G) : RodSuccess g c := by
  intro R E _ _ _ _ M μ hμ hf
  apply hc hμ
  let _ : DecidableEq (GraphFKEdge R E M) := fun a b => Classical.propDecidable (a = b)
  intro r t A ha
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (orderedMeasuredEventMass_nonneg μ hμ A)) (hf r t A ha)
  exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right h (by positivity)) (by norm_num)

namespace SpatialGrid
variable {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {H : SpatialGrid R}
  {p q : R ⊕ R → Bool}

theorem Periods.chargedContact (hp : H.Periods p q) {M : ℕ}
    (Q : GraphFKEdge R (R ⊕ R) M → Bool)
    (hQ : binaryIncidence (graphFKSrc src) (graphFKDst H.dst) (binaryBit ∘ Q) = 0) :
    ChargedContact (oddPart (graphFKSrc src) (graphFKDst H.dst) Q)
      (partCharge (graphFKSrc src) (graphFKDst H.dst) Q (spatialSeam p))
      (partCharge (graphFKSrc src) (graphFKDst H.dst) Q (spatialSeam q)) := by
  intro i j hne
  have h := partEdges_cycle _ _ _ hQ
  obtain ⟨e,f,he,hf,hc⟩ := hp.contact (h i) (h j) hne
  exact ⟨_,_,(partEdges_eq_true _ _ _ he).2,(partEdges_eq_true _ _ _ hf).1,hc⟩

theorem Periods.supportSpan (hp : H.Periods p q) (hc : RodSuccess G c)
    (hg : 0 < g) (hgG : g ≤ G) (K : R ⊕ R → ℝ) (M : ℕ) :
    SupportSpan (graphFKSrc src) (graphFKDst H.dst) (graphFKCoupling M K g)
      (spatialSeam p) (spatialSeam q) c :=
  RodSuccess.supportSpan (hc.of_le hgG) hg K _ _ hp.chargedContact

def coverRatio (H : SpatialGrid R) (K : R ⊕ R → ℝ) (g : ℝ) (M : ℕ)
    (p : R ⊕ R → Bool) :=
  sheetPartition (graphFKSrc src) (graphFKDst H.dst) (graphFKCoupling M K g)
    (spatialSeam p) 0 0 /
    Real.exp (2 * fieldLogZ (graphFKSrc src) (graphFKDst H.dst) (graphFKCoupling M K g) 0)

omit [Fintype R] [DecidableEq R] [Nonempty R] in
theorem spatialSeam_xor (p q : R ⊕ R → Bool) (M : ℕ) :
    spatialSeam (M := M) (R := R) (fun e => p e ^^ q e) =
      fun e => spatialSeam p e ^^ spatialSeam q e := by
  funext e
  cases e <;> rfl

theorem Periods.sum_ge (hp : H.Periods p q) (hc : RodSuccess G c) (hc₀ : 0 < c)
    (hg : 0 < g) (hgG : g ≤ G) {K : R ⊕ R → ℝ} (hK : 0 ≤ K) (M : ℕ) :
    c/4 ≤ H.coverRatio K g M p + H.coverRatio K g M q +
      H.coverRatio K g M (fun e => p e ^^ q e) := by
  have hJ : 0 ≤ graphFKCoupling (V := R) M K g :=
    graphFKCoupling_nonneg M K g hg hK
  unfold coverRatio
  rw [← add_div,← add_div,le_div_iff₀ (Real.exp_pos _),spatialSeam_xor]
  exact cover_sum_ge _ _ hJ _ _ hc₀ (hp.supportSpan hc hg hgG K M)

/-- Equation (I.6) with a single constant chosen before the torus,
mesh, interaction and field. -/
theorem exists_three_cover (hG : 0 ≤ G) :
    ∃ a : ℝ, 0 < a ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (H : SpatialGrid V) (p q : V ⊕ V → Bool), H.Periods p q →
      ∀ (K : V ⊕ V → ℝ), 0 ≤ K → ∀ g : ℝ, 0 < g → g ≤ G → ∀ M : ℕ,
        a ≤ H.coverRatio K g M p + H.coverRatio K g M q +
          H.coverRatio K g M (fun e => p e ^^ q e) := by
  obtain ⟨c,hc,_,hs⟩ := exists_rodSuccess hG
  refine ⟨c/4,by positivity,?_⟩
  intro V _ _ _ H p q hp K hK g hg hgG M
  exact hp.sum_ge hs hc hg hgG hK M

theorem Periods.diagonal (hp : H.Periods p q) (hc : RodSuccess G c)
    (hc₀ : 0 < c) (hc₁ : c ≤ 1) (hg : 0 < g) (hgG : g ≤ G)
    {K : R ⊕ R → ℝ} (hK : 0 ≤ K) (M : ℕ)
    (he : sheetPartition (graphFKSrc src) (graphFKDst H.dst) (graphFKCoupling M K g)
      (spatialSeam p) 0 0 = sheetPartition (graphFKSrc src) (graphFKDst H.dst)
        (graphFKCoupling M K g) (spatialSeam q) 0 0) :
    2 * fieldLogZ (graphFKSrc src) (graphFKDst H.dst) (graphFKCoupling M K g) 0 +
        Real.log ((c/12)^2) ≤
      Real.log (sheetPartition (graphFKSrc src) (graphFKDst H.dst) (graphFKCoupling M K g)
        (spatialSeam (fun e => p e ^^ q e)) 0 0) := by
  rw [spatialSeam_xor]
  exact diagonal_cover_ge _ _ (graphFKCoupling_nonneg M K g hg hK) _ _ hc₀ hc₁
    (hp.supportSpan hc hg hgG K M) he

end SpatialGrid

end TFIMCKG
