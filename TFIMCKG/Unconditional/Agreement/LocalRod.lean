module
public import TFIMCKG.Unconditional.Agreement.LocalBridge
public import TFIMCKG.Unconditional.Sharpness.Pin
public import TFIMCKG.OrderedFKRectFaceIncidence
public import TFIMCKG.OrderedFKCoarseOccupancyPairMesh

/-! The temporal comparison costs only a fixed factor at each rod. Combine
it with the local spatial bound to cover both kinds of FK observations. -/
@[expose] public noncomputable section
namespace TFIMCKG.Agreement
open TFIMCKG.Sharpness
open scoped Classical BigOperators

variable {r R M : ℕ}

/-- Margin for one additional step to an incident bond. -/
def RodDeep (r R : ℕ) (x : Site (2*R+1)) : Prop :=
  r+1 < x.1.val ∧ x.1.val + 2*r + 1 < 2*R ∧ r+1 < x.2.val ∧ x.2.val + 2*r + 1 < 2*R

theorem RodDeep.deep {x : Site (2*R+1)} (h : RodDeep r R x) : Deep r R x := by
  unfold RodDeep at h
  unfold Deep
  omega

theorem RodDeep.interior {x : Site (2*R+1)} (h : RodDeep r R x) : ¬ criticalBoxBoundary R x := by
  unfold RodDeep at h
  unfold criticalBoxBoundary
  omega

theorem RodDeep.incident {x : Site (2*R+1)} (h : RodDeep r R x)
    (e : OrderedRectBond (2*R) (2*R)) (he : orderedRectBondSrc e = x ∨ orderedRectBondDst e = x) :
    Deep r R (orderedRectBondSrc e) := by
  rcases he with rfl|rfl
  · exact h.deep
  · have hf := orderedRectBond_forward e
    simp only [orderedRectForward, Fin.ext_iff] at hf
    unfold RodDeep at h
    unfold Deep
    omega

/-- The summed pin excess over the time circle for either a bridge or a rod. -/
def tagGap (R M : ℕ) (K g : ℝ) (z : OrderedCenteredHaloInterior R ⊕ Site (2*R+1)) : ℝ :=
  ∑ t : Fin (M+1), pinExcess (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
    (graphFKCoupling M (fun _ => K) g) (Prod.fst ⁻¹' {x | criticalBoxBoundary R x})
    (orderedFKTaggedMeshCell z t)

theorem tagGap_bridge (R M : ℕ) (K g : ℝ) (e : OrderedCenteredHaloInterior R) :
    tagGap R M K g (.inl e) = bridgeGap R M K g e := by
  unfold bridgeGap
  simp_rw [meshEdge_free]
  rfl

theorem tagGap_rod_le (hr : 0 < r) (M : ℕ) {K g : ℝ} (hK : 0 < K) (hg : 0 < g)
    (x : Site (2*R+1)) (hx : RodDeep r R x) :
    tagGap R M K g (.inr x) ≤ 8*g*Real.exp (8*K) * densityGap K g (r,M) := by
  let I := Finset.univ.filter (fun e => orderedRectBondSrc e = x ∨ orderedRectBondDst e = x)
  have hi : (I.card:ℝ) ≤ 4 := by exact_mod_cast orderedRectFaceIncident_card_le x
  have hd := densityGap_nonneg hK.le hg (r,M)
  have hsum : (∑ e ∈ I, tagGap R M K g (.inl e)) ≤ 4 * densityGap K g (r,M) := by
    calc
      _ ≤ ∑ _ ∈ I, densityGap K g (r,M) := by
        apply Finset.sum_le_sum
        intro e he
        rw [tagGap_bridge]
        exact bridgeGap_le_densityGap hr M hK.le hg e (hx.incident e (Finset.mem_filter.mp he).2)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hi hd
  have hexp : Real.exp (2 * ∑ _ ∈ I, K) ≤ Real.exp (8*K) := by
    rw [Real.exp_le_exp]
    linarith only [orderedRectFaceIncident_budget (fun _ => K) K hK.le (fun _ => le_rfl) x]
  have ht := pin_temporal_sum_le (@orderedRectBondSrc (2*R) (2*R)) orderedRectBondDst
    (fun _ => K) (fun _ => hK) {v | criticalBoxBoundary R v} M g hg x hx.interior
  dsimp only at ht
  have ht' : tagGap R M K g (.inr x) ≤ 2*g * Real.exp (2 * ∑ _ ∈ I, K) *
      ∑ e ∈ I, tagGap R M K g (.inl e) := by
    convert ht using 6
    all_goals first | rfl | (ext i; simp [I])
  calc
    _ ≤ 2*g * Real.exp (2 * ∑ _ ∈ I, K) * (4 * densityGap K g (r,M)) :=
      ht'.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ ≤ 2*g * Real.exp (8*K) * (4 * densityGap K g (r,M)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
    _ = _ := by ring

/-- Fit used to register a finite set of local coordinates in the interior
of a larger square, preserving the ambient physical labels. -/
theorem centerFit (r : ℕ) : OrderedDisplacedSquareFit r (4*r+1) (3*r+1) (3*r+1) :=
  ⟨by omega, by omega, by omega, by omega⟩

theorem centerFit_center (r : ℕ) : orderedDisplacedSquareCenter r (4*r+1) (3*r+1) (3*r+1) = 0 := by
  apply Prod.ext <;> change (((3*r+1+r:ℕ):ℤ) - ((4*r+1:ℕ):ℤ)) = 0 <;> omega

theorem centerFit_deep (hr : 0 < r) (x : Site (2*r+1)) :
    RodDeep r (4*r+1) (orderedFKCenteredSiteEmbedding (centerFit r) x) := by
  have hx := x.1.isLt
  have hy := x.2.isLt
  change r+1 < 3*r+1+x.1.val ∧ 3*r+1+x.1.val+2*r+1 < 2*(4*r+1) ∧
    r+1 < 3*r+1+x.2.val ∧ 3*r+1+x.2.val+2*r+1 < 2*(4*r+1)
  omega

theorem tagGap_center_le (hr : 0 < r) (M : ℕ) {K g : ℝ} (hK : 0 < K) (hg : 0 < g)
    (z : OrderedCenteredHaloInterior r ⊕ Site (2*r+1)) :
    tagGap (4*r+1) M K g
      (Sum.map (orderedFKCenteredBondEmbedding (centerFit r))
        (orderedFKCenteredSiteEmbedding (centerFit r)) z) ≤
    (1 + 8*g*Real.exp (8*K)) * densityGap K g (r,M) := by
  have hd := densityGap_nonneg hK.le hg (r,M)
  cases z with
  | inl e =>
    rw [Sum.map_inl, tagGap_bridge]
    refine (bridgeGap_le_densityGap hr M hK.le hg _ ?_).trans
      (le_mul_of_one_le_left hd (le_add_of_nonneg_right (by positivity)))
    rcases orderedFKCenteredEmbedding_incidence (centerFit r) e with hh|hh
    · rw [← hh.1]
      exact (centerFit_deep hr _).deep
    · rw [← hh.2]
      exact (centerFit_deep hr _).deep
  | inr x =>
    exact (tagGap_rod_le hr M hK hg _ (centerFit_deep hr x)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd)

end TFIMCKG.Agreement
