module
public import TFIMCKG.Unconditional.Agreement.LocalRod
public import TFIMCKG.OrderedFKDyadicVolumeComparison

/-! From single-bit comparison to finite-dimensional distributions. For a
test in [0,1] depending on a list of bits, the sum of those bits minus the
test is increasing. Repeated labels are allowed. -/
@[expose] public noncomputable section
namespace TFIMCKG.Agreement
open TFIMCKG.Sharpness Sharpness.Law
open scoped Classical BigOperators

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]

omit [Fintype V] in
private theorem mean_one_sub (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (P : Set V) (F : (E → Bool) → ℝ) :
    orderedFKPinSetMean s d J P (fun a => 1 - F a) =
      1 - orderedFKPinSetMean s d J P F := by
  rw [orderedFKPinSetMean_sub _ _ _ _ (fun _ => 1)]
  congr 1
  unfold orderedFKPinSetMean
  simp only [mul_one]
  exact div_self (orderedFKPinSetRaw_sum_pos s d J hJ P).ne'

omit [Fintype E] in
private theorem bit_jump (i : E) {a b : E → Bool} (hab : a ≤ b) (h : a i ≠ b i) :
    bit i b - bit i a = 1 := by
  have hi := hab i
  unfold bit
  cases ha : a i <;> cases hb : b i <;> simp_all
  exact False.elim ((by decide : ¬ ((true : Bool) ≤ false)) hi)

omit [Fintype E] in
private theorem monotone_minus (u : I → E) (F : (E → Bool) → ℝ)
    (hF : ∀ a, F a ∈ Set.Icc (0:ℝ) 1)
    (hread : ∀ a b, (∀ i, a (u i) = b (u i)) → F a = F b) :
    Monotone (fun a => (∑ i, bit (u i) a) - (1 - F a)) := by
  intro a b hab
  dsimp only
  by_cases h : ∀ i, a (u i) = b (u i)
  · rw [hread _ _ h]
    exact sub_le_sub (Finset.sum_le_sum fun _ _ => bit_mono _ hab) le_rfl
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hsum : 1 ≤ (∑ i, bit (u i) b) - ∑ i, bit (u i) a := by
    rw [← Finset.sum_sub_distrib, ← bit_jump _ hab hi]
    exact Finset.single_le_sum (fun j _ => sub_nonneg.mpr (bit_mono (u j) hab))
      (Finset.mem_univ i)
  linarith only [hsum, (hF b).1, (hF a).2]

private theorem pin_test_lower (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (P : Set V) (u : I → E) (F : (E → Bool) → ℝ)
    (hF : ∀ a, F a ∈ Set.Icc (0:ℝ) 1)
    (hread : ∀ a b, (∀ i, a (u i) = b (u i)) → F a = F b) :
    orderedFKPinSetMean s d J ∅ F - orderedFKPinSetMean s d J P F ≤
      ∑ i, pinExcess s d J P (u i) := by
  let G (a : E → Bool) := (∑ i, bit (u i) a) - (1 - F a)
  have hm : Monotone G := monotone_minus u F hF hread
  let H (a : E → Bool) := 1 - (1 - F a - ∑ i, bit (u i) a)
  have he (a : E → Bool) : H a = 1 + G a := by unfold H G; ring
  have h₀ (a : E → Bool) : 0 ≤ H a := by
    have hb : 0 ≤ ∑ i, bit (u i) a := Finset.sum_nonneg fun _ _ => bit_nonneg _ _
    unfold H
    linarith only [hb, (hF a).1]
  have h := fkFreeAverage_le_orderedFKPinSetMean s d J hJ P H h₀ (by
    intro a b hab
    rw [he, he]
    exact add_le_add_right (hm hab) _)
  rw [← orderedFKPinSetMean_empty] at h
  unfold H at h
  simp_rw [mean_one_sub _ _ _ hJ, orderedFKPinSetMean_sub _ _ _ _ (fun a => 1 - F a),
    mean_one_sub _ _ _ hJ, orderedFKPinSetMean_sum] at h
  simp only [pinExcess, Finset.sum_sub_distrib, ← orderedFKPinSetMean_empty]
  linarith only [h]

theorem pin_test_bound (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (P : Set V) (u : I → E) (F : (E → Bool) → ℝ)
    (hF : ∀ a, F a ∈ Set.Icc (0:ℝ) 1)
    (hread : ∀ a b, (∀ i, a (u i) = b (u i)) → F a = F b) :
    |orderedFKPinSetMean s d J P F - fkFreeAverage s d J F| ≤
      ∑ i, pinExcess s d J P (u i) := by
  have hf (a : E → Bool) : 1 - F a ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hF a).2, sub_le_self _ (hF a).1⟩
  have h := pin_test_lower s d J hJ P u (fun a => 1 - F a) hf
    (fun a b ha => congrArg (1 - ·) (hread a b ha))
  rw [mean_one_sub _ _ _ hJ, mean_one_sub _ _ _ hJ, sub_sub_sub_cancel_left] at h
  rw [← orderedFKPinSetMean_empty, abs_le]
  exact ⟨neg_le.mpr (by rw [neg_sub]; exact pin_test_lower s d J hJ P u F hF hread), h⟩

omit [Fintype I] in
private theorem dyadic_read {M : ℕ} (q : I → OrderedFKDyadicIndex (E ⊕ V))
    (F : (I → Bool) → ℝ) (a b : GraphFKEdge V E M → Bool)
    (h : ∀ z : I × Fin (M+1), a (orderedFKTaggedMeshCell (q z.1).1 z.2) =
      b (orderedFKTaggedMeshCell (q z.1).1 z.2)) :
    orderedFKDyadicTestMesh q F a = orderedFKDyadicTestMesh q F b := by
  unfold orderedFKDyadicTestMesh
  apply congrArg F
  funext i
  have he (t : Fin (M+1)) :
      orderedFKMeshHasMark a (q i).1 t ↔ orderedFKMeshHasMark b (q i).1 t := by
    rw [orderedFKTaggedMeshCell_hasMark, orderedFKTaggedMeshCell_hasMark]
    exact (congrArg (· = _) (h (i,t))).to_iff
  have hm : orderedFKMeshDyadicOccupies M a (q i) ↔ orderedFKMeshDyadicOccupies M b (q i) := by
    simp only [orderedFKMeshDyadicOccupies, he]
  simp only [orderedFKMeshDyadicCode, hm]

/-- Uniform discrepancy bound for an arbitrary [0,1]-valued cylinder. -/
theorem mesh_test_bound (R M : ℕ) {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g)
    (q : I → OrderedFKDyadicIndex (OrderedCenteredHaloInterior R ⊕ Site (2*R+1)))
    (F : (I → Bool) → ℝ) (hF : ∀ a, F a ∈ Set.Icc (0:ℝ) 1) :
    let s := @orderedRectBondSrc (2*R) (2*R)
    let d := @orderedRectBondDst (2*R) (2*R)
    let J := fun _ : OrderedCenteredHaloInterior R => K
    |meshCountTiltedMean M (graphMeshTrotterOpen M J g)
        (graphMeshUnpinnedClusters M s d {x | criticalBoxBoundary R x}) (orderedFKDyadicTestMesh q F)
      - fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (orderedFKDyadicTestMesh q F)| ≤ ∑ i, tagGap R M K g (q i).1 := by
  intro s d J
  rw [orderedFKWiredMesh_countTilt_eq_pinSetMean]
  have h := pin_test_bound (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    (graphFKCoupling_nonneg M J g hg (fun _ => hK)) (Prod.fst ⁻¹' {x | criticalBoxBoundary R x})
    (fun z : I × Fin (M+1) => orderedFKTaggedMeshCell (q z.1).1 z.2)
    (orderedFKDyadicTestMesh q F) (fun _ => hF _) (dyadic_read q F)
  rw [Fintype.sum_prod_type] at h
  exact h

end TFIMCKG.Agreement
