module
public import TFIMCKG.Unconditional.Agreement.SquareEmbedding

/-! A bond in a large square admits a translate from every site in a test
subsquare of a smaller square. The resulting pointwise estimate has no
mesh dependence and no multiplicative factor growing with volume. -/
@[expose] public noncomputable section
namespace TFIMCKG.Agreement
open Filter
open scoped Classical BigOperators Topology

variable {r R dx dy : ℕ}

/-- Room for translated radius-`r` squares containing the indicated site. -/
def Deep (r R : ℕ) (x : Site (2*R+1)) : Prop :=
  r < x.1.val ∧ x.1.val + 2*r < 2*R ∧ r < x.2.val ∧ x.2.val + 2*r < 2*R

private def trialBond (hr : 0 < r) (e : OrderedRectBond (2*R) (2*R))
    (x : Site (r+1)) : OrderedRectBond (2*r) (2*r) :=
  match e with
  | .inl _ => .inl (⟨x.1.val,by have := x.1.isLt; omega⟩,
      ⟨x.2.val,by have := x.2.isLt; omega⟩)
  | .inr _ => .inr (⟨x.1.val,by have := x.1.isLt; omega⟩,
      ⟨x.2.val,by have := x.2.isLt; omega⟩)

private theorem trialBond_injective (hr : 0 < r) (e : OrderedRectBond (2*R) (2*R)) :
    Function.Injective (trialBond hr e) := by
  intro x y h
  apply Prod.ext
  · apply Fin.ext
    have he := congrArg (fun i => (orderedRectBondSrc i).1.val) h
    cases e <;> exact he
  · apply Fin.ext
    have he := congrArg (fun i => (orderedRectBondSrc i).2.val) h
    cases e <;> exact he

private theorem embed_bond_eq (h : OrderedDisplacedSquareFit r R dx dy)
    (i : OrderedRectBond (2*r) (2*r)) (e : OrderedRectBond (2*R) (2*R))
    (hs : orderedFKCenteredSiteEmbedding h (orderedRectBondSrc i) = orderedRectBondSrc e)
    (hd : orderedFKCenteredSiteEmbedding h (orderedRectBondDst i) = orderedRectBondDst e) :
    orderedFKCenteredBondEmbedding h i = e := by
  rcases orderedFKCenteredEmbedding_incidence h i with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact orderedRectBond_eq (ha.symm.trans hs) (hb.symm.trans hd)
  · have h' := orderedRectBond_forward (orderedFKCenteredBondEmbedding h i)
    rw [← hb, ← ha, hd, hs] at h'
    exact False.elim (orderedRectForward_not_rev (orderedRectBond_forward e) h')

private theorem trialBond_fit (hr : 0 < r) (e : OrderedRectBond (2*R) (2*R))
    (h : Deep r R (orderedRectBondSrc e)) (x : Site (r+1)) :
    ∃ dx dy, ∃ h : OrderedDisplacedSquareFit r R dx dy,
      orderedFKCenteredBondEmbedding h (trialBond hr e x) = e := by
  let y := orderedRectBondSrc e
  have hx := x.1.isLt
  have hy := x.2.isLt
  change Deep r R y at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  let fit : OrderedDisplacedSquareFit r R (y.1.val - x.1.val) (y.2.val - x.2.val) :=
    ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨_, _, fit, embed_bond_eq fit _ e ?_ ?_⟩
  · apply Prod.ext
    · apply Fin.ext
      have ha : y.1.val - x.1.val + x.1.val = y.1.val := by omega
      cases e <;> exact ha
    · apply Fin.ext
      have ha : y.2.val - x.2.val + x.2.val = y.2.val := by omega
      cases e <;> exact ha
  · have ha : y.1.val - x.1.val + x.1.val = y.1.val := by omega
    have hb : y.2.val - x.2.val + x.2.val = y.2.val := by omega
    apply Prod.ext
    · apply Fin.ext
      cases e with
      | inl p =>
        change _ - x.1.val + (x.1.val + 1) = _ + 1
        rw [← Nat.add_assoc, ha]
        rfl
      | inr p => exact ha
    · apply Fin.ext
      cases e with
      | inl p => exact hb
      | inr p =>
        change _ - x.2.val + (x.2.val + 1) = _ + 1
        rw [← Nat.add_assoc, hb]
        rfl

/-- Local bridge excess is bounded by the area-normalized excess of a
smaller square. The inner test square has exactly `(r+1)^2` placements. -/
theorem bridgeGap_le_densityGap (hr : 0 < r) (M : ℕ) {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g)
    (e : OrderedRectBond (2*R) (2*R)) (h : Deep r R (orderedRectBondSrc e)) :
    bridgeGap R M K g e ≤ densityGap K g (r,M) := by
  have hi : (∑ _ : Site (r+1), bridgeGap R M K g e) ≤ ∑ i, bridgeGap r M K g i := by
    apply Finset.sum_le_sum_of_injOn (trialBond hr e) (trialBond_injective hr e).injOn
      (Finset.subset_univ _)
    · intro x _
      obtain ⟨_,_,fit,hfit⟩ := trialBond_fit hr e h x
      have hle := bridgeGap_embed fit M hK hg (trialBond hr e x)
      rwa [hfit] at hle
    · exact fun _ _ _ => bridgeGap_nonneg _ _ hK hg _
  rw [densityGap_eq_sum, le_div_iff₀ (by positivity), mul_comm, sq]
  simpa only [Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, nsmul_eq_mul] using hi

/-- Uniform over the positions in a growing central subbox and all times. -/
theorem bridgeGap_tendsto {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g)
    (h : Tendsto (densityGap K g) (sample : Filter (ℕ × ℕ)) (𝓝 0))
    (R : ℕ → ℕ) (e : ∀ r, OrderedRectBond (2*R r) (2*R r))
    (he : ∀ᶠ r in atTop, Deep r (R r) (orderedRectBondSrc (e r))) :
    Tendsto (fun x : ℕ × ℕ => bridgeGap (R x.1) x.2 K g (e x.1))
      (sample : Filter (ℕ × ℕ)) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => bridgeGap_nonneg _ _ hK hg _) ?_
  refine eventually_sample ?_
  filter_upwards [eventually_gt_atTop 0,he] with r hr he
  exact Eventually.of_forall fun M => bridgeGap_le_densityGap hr M hK hg (e r) he

end TFIMCKG.Agreement
