module
public import TFIMCKG.OrderedClusterColorTail
public import TFIMCKG.OrderedFullSquareWitness

/-! Given the physical cluster geometry, exact independent cluster
colors make the two observed block signs equal except with the
manuscript's weighted small-cluster tail. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 800000

variable {C X : Type*} [Fintype C]

def orderedBlockClusterOccupancy (block : Finset X) (q : X → C) (c : C) : ℝ :=
  ((block.filter (fun x => q x = c)).card : ℝ)

/-- Counting the same spins by their actual FK cluster gives exactly
the measured block magnetization. -/
theorem orderedBlockCluster_sum (block : Finset X) (q : X → C) (f : C → ℝ) :
    (∑ c, orderedBlockClusterOccupancy block q c*f c) = ∑ x ∈ block, f (q x) := by
  classical
  have h (c : C) : orderedBlockClusterOccupancy block q c*f c =
      ∑ x ∈ block, (if q x = c then f c else 0) := by
    unfold orderedBlockClusterOccupancy
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq]
  simp

theorem orderedBlockClusterOccupancy_sum (block : Finset X) (q : X → C) :
    (∑ c, orderedBlockClusterOccupancy block q c) = (block.card:ℝ) := by
  simpa using orderedBlockCluster_sum block q (fun _ => (1:ℝ))

def orderedSmallFiberWeight (block : Finset X) (q : X → C) (small : C → Prop) (c : C) : ℝ :=
  if small c then orderedBlockClusterOccupancy block q c else 0

def orderedCompetitorFiberWeight (block : Finset X) (q : X → C) (W : C) (small : C → Prop) (c : C) : ℝ :=
  if c ≠ W ∧ ¬small c then orderedBlockClusterOccupancy block q c else 0

theorem orderedSmallFiberBudget (block : Finset X) (q : X → C) (small : C → Prop) (B : ℝ)
    (hB : 0 ≤ B) (hSmall : ∀ c, small c → orderedBlockClusterOccupancy block q c ≤ B) :
    (∑ c, (orderedSmallFiberWeight block q small c)^2) ≤ B*(block.card:ℝ) := by
  apply orderedClusterColor_weighted_square_budget _ B (block.card:ℝ) _ _ _ hB
  · intro c
    unfold orderedSmallFiberWeight orderedBlockClusterOccupancy
    split_ifs <;> positivity
  · intro c
    unfold orderedSmallFiberWeight
    split_ifs with hc
    · exact hSmall c hc
    · exact hB
  · rw [← orderedBlockClusterOccupancy_sum block q]
    apply Finset.sum_le_sum
    intro c _
    unfold orderedSmallFiberWeight orderedBlockClusterOccupancy
    split_ifs
    · exact le_rfl
    · positivity

/-- Unless the small cluster noise exceeds the margin, the block
inherits the sign of its shared large cluster exactly. -/
theorem orderedBlockColor_agrees_of_good_geometry (blocks : Bool → Finset X)
    (q : X → C) (W : C) (small : C → Prop) (hW : ¬small W)
    (t : Bool) (color : C → Bool) (a B : ℝ)
    (hBig : B+a ≤ orderedBlockClusterOccupancy (blocks t) q W)
    (hCompetitors : (∑ c, orderedCompetitorFiberWeight (blocks t) q W small c) ≤ B)
    (hSmall : |orderedClusterColorSum (orderedSmallFiberWeight (blocks t) q small) color| < a) :
    orderedBlockSpinLabels blocks (fun x => color (q x)) t = some (color W) := by
  let S := orderedClusterColorSum (orderedSmallFiberWeight (blocks t) q small) color
  let L := orderedClusterColorSum (orderedCompetitorFiberWeight (blocks t) q W small) color
  let Cw := orderedBlockClusterOccupancy (blocks t) q W
  have hM : orderedBlockMagnetization blocks (fun x => color (q x)) t =
      Cw*spin (color W) + L + S := by
    unfold orderedBlockMagnetization
    rw [← orderedBlockCluster_sum (blocks t) q (fun c => spin (color c))]
    unfold L S orderedClusterColorSum
    rw [show Cw*spin (color W) = ∑ c, (if c=W then Cw*spin (color W) else (0:ℝ)) by simp]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : c = W
    · subst c
      simp [orderedSmallFiberWeight,orderedCompetitorFiberWeight,hW,Cw]
    · by_cases hs : small c <;> simp [hc,hs,orderedSmallFiberWeight,orderedCompetitorFiberWeight]
  have hL : |L| ≤ B := by
    unfold L orderedClusterColorSum
    calc
      _ ≤ ∑ c, |orderedCompetitorFiberWeight (blocks t) q W small c * spin (color c)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c, orderedCompetitorFiberWeight (blocks t) q W small c := by
        apply Finset.sum_congr rfl
        intro c _
        have h : 0 ≤ orderedCompetitorFiberWeight (blocks t) q W small c := by
          unfold orderedCompetitorFiberWeight orderedBlockClusterOccupancy
          split_ifs <;> positivity
        rw [abs_mul,abs_of_nonneg h]
        cases color c <;> simp [spin]
      _ ≤ _ := hCompetitors
  have a1 := (abs_lt.mp hSmall).1
  have a2 := (abs_lt.mp hSmall).2
  have b1 := (abs_le.mp hL).1
  have b2 := (abs_le.mp hL).2
  unfold orderedBlockSpinLabels
  rw [hM]
  change B+a ≤ Cw at hBig
  cases he : color W
  · have ht : Cw*spin false+L+S < 0 := by norm_num [spin]; linarith
    simp [ht,not_lt_of_ge ht.le]
  · have ht : 0 < Cw*spin true+L+S := by norm_num [spin]; linarith
    simp [ht]

theorem orderedClusterColorMass_union_le (P Q : (C → Bool) → Prop) :
    orderedClusterColorMass (fun a => P a ∨ Q a) ≤ orderedClusterColorMass P + orderedClusterColorMass Q := by
  unfold orderedClusterColorMass
  rw [← add_div,← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  by_cases h : P a <;> by_cases h' : Q a <;> simp [h,h']

theorem orderedClusterColorMass_mono {P Q : (C → Bool) → Prop} (h : ∀ a, P a → Q a) :
    orderedClusterColorMass P ≤ orderedClusterColorMass Q := by
  unfold orderedClusterColorMass
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  by_cases hP : P a
  · simp [hP,h a hP]
  · by_cases hQ : Q a <;> simp [hP,hQ]

/-- The probability of a closed neighboring-block edge after
conditioning on good FK cluster geometry. No assumption about
the law of large competitor signs is needed. -/
theorem orderedTwoBlockColor_fail_le (blocks : Bool → Finset X)
    (q : X → C) (W : C) (small : C → Prop) (hW : ¬small W)
    (a B D : ℝ) (ha : 0 ≤ a) (hD : 0 < D)
    (hBig : ∀ t, B+a ≤ orderedBlockClusterOccupancy (blocks t) q W)
    (hCompetitors : ∀ t, (∑ c, orderedCompetitorFiberWeight (blocks t) q W small c) ≤ B)
    (hBudget : ∀ t, (∑ c, (orderedSmallFiberWeight (blocks t) q small c)^2) ≤ D) :
    orderedClusterColorMass (fun color => ¬∃ s : Bool, ∀ t,
      orderedBlockSpinLabels blocks (fun x => color (q x)) t = some s) ≤
      4*Real.exp (-a^2/(2*D)) := by
  let Bad (t : Bool) (color : C → Bool) :=
    a ≤ |orderedClusterColorSum (orderedSmallFiberWeight (blocks t) q small) color|
  have hBad (t) := orderedClusterColor_abs_le (orderedSmallFiberWeight (blocks t) q small)
    a D ha hD (hBudget t)
  have hc (c : C → Bool) (hc : ¬∃ s : Bool, ∀ t,
      orderedBlockSpinLabels blocks (fun x => c (q x)) t = some s) : Bad false c ∨ Bad true c := by
    by_contra h
    push Not at h
    apply hc
    refine ⟨c W,?_⟩
    intro t
    apply orderedBlockColor_agrees_of_good_geometry blocks q W small hW t c a B (hBig t) (hCompetitors t)
    cases t
    · exact lt_of_not_ge h.1
    · exact lt_of_not_ge h.2
  exact (orderedClusterColorMass_mono hc).trans
    ((orderedClusterColorMass_union_le (Bad false) (Bad true)).trans (by linarith only [hBad false,hBad true]))

end TFIMCKG
