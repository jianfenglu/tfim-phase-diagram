module
public import TFIMCKG.OrderedTwoBlockColor
public import TFIMCKG.FiniteFKAssociation

/-! Exact Edwards–Sokal conditional coloring on the original finite
physical FK geometry. The two-block color estimate applies directly
to the measured spin at the time-zero seam via a vertex query. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 700000

variable {V E X : Type*} [Fintype V] [Fintype E]

def orderedFKClusterBadSpinMass (s d : E → V) (J : E → ℝ) (a : E → Bool)
    (P : (V → Bool) → Prop) : ℝ :=
  ∑ z : V → Bool, if P z then fkJointWeight s d J a z else 0

/-- Condition on the full literal FK geometry. Free Edwards–Sokal
colors are uniform on clusters, not on sites. In the cross-multiplied
form the identity even holds on zero bond-weight configurations. -/
theorem orderedFKClusterBadSpinMass_eq_colorMass (s d : E → V) (J : E → ℝ) (a : E → Bool)
    (P : (V → Bool) → Prop) :
    orderedFKClusterBadSpinMass s d J a P =
    fkFreeBondMarginal s d J a *
      orderedClusterColorMass (fun color : Quotient (fkClusterSetoid s d a) → Bool =>
        P (fun x => color (Quotient.mk _ x))) := by
  classical
  let C := Quotient (fkClusterSetoid s d a)
  let P₀ := fun z : V → Bool => fkColorCompatible s d a z
  let A := fun z : V → Bool => if P z then (1:ℝ) else 0
  let A' := fun color : C → Bool => A (fun x => color (Quotient.mk _ x))
  let W := fkBondWeight J a
  have hS : (∑ z : V → Bool, if P₀ z then A z else 0) = ∑ z : {z : V → Bool // P₀ z}, A z.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter P₀) (fun x => by simp) A
  have hIso : (∑ z : {z : V → Bool // P₀ z}, A z.val) = ∑ color : C → Bool, A' color := by
    apply Fintype.sum_equiv (fkClusterColorEquiv s d a)
    intro z
    rfl
  have hCount : fkFreeBondMarginal s d J a = (2:ℝ)^Fintype.card C * W := by
    unfold fkFreeBondMarginal
    exact fkFreeBondWeight_eq_two_pow_clusters s d J a
  calc
    _ = W * ∑ z : V → Bool, if P₀ z then A z else 0 := by
      unfold orderedFKClusterBadSpinMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h₁ : P z <;> by_cases h₂ : fkColorCompatible s d a z <;> simp [P₀,A,W,fkJointWeight,h₁,h₂]
    _ = W * ∑ color : C → Bool, A' color := by rw [hS,hIso]
    _ = _ := by
      have hC : orderedClusterColorMass (fun color : Quotient (fkClusterSetoid s d a) → Bool =>
          P (fun x => color (Quotient.mk _ x))) =
          (∑ color : C → Bool, A' color) / (2:ℝ)^Fintype.card C := by
        unfold orderedClusterColorMass
        apply congrArg₂ (· / ·)
        · apply Finset.sum_congr (by ext color; simp)
          intro color _
          by_cases h : P (fun x => color (Quotient.mk (fkClusterSetoid s d a) x)) <;>
            simp [A',A,h]
        · rfl
      rw [hCount,hC]
      field_simp

theorem orderedFKTwoBlockColor_fail_fixed_geometry (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (w : E → Bool) (blocks : Bool → Finset X) (query : X → V)
    (W : Quotient (fkClusterSetoid s d w)) (small : Quotient (fkClusterSetoid s d w) → Prop)
    (hW : ¬small W) (a B D : ℝ) (ha : 0 ≤ a) (hD : 0 < D)
    (hBig : ∀ t, B+a ≤ orderedBlockClusterOccupancy (blocks t)
      (fun x => Quotient.mk (fkClusterSetoid s d w) (query x)) W)
    (hCompetitors : ∀ t, (∑ c, orderedCompetitorFiberWeight (blocks t)
      (fun x => Quotient.mk (fkClusterSetoid s d w) (query x)) W small c) ≤ B)
    (hBudget : ∀ t, (∑ c, (orderedSmallFiberWeight (blocks t)
      (fun x => Quotient.mk (fkClusterSetoid s d w) (query x)) small c)^2) ≤ D) :
    orderedFKClusterBadSpinMass s d J w (fun z => ¬∃ k : Bool, ∀ t,
        orderedBlockSpinLabels blocks (fun x => z (query x)) t = some k) ≤
      (4*Real.exp (-a^2/(2*D)))*fkFreeBondMarginal s d J w := by
  rw [orderedFKClusterBadSpinMass_eq_colorMass,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (fkFreeBondMarginal_nonneg s d J hJ w)
  exact orderedTwoBlockColor_fail_le blocks (fun x => Quotient.mk _ (query x)) W small hW
    a B D ha hD hBig hCompetitors hBudget

theorem orderedFKClusterBadSpinMass_le_marginal (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (w : E → Bool) (P : (V → Bool) → Prop) :
    orderedFKClusterBadSpinMass s d J w P ≤ fkFreeBondMarginal s d J w := by
  unfold orderedFKClusterBadSpinMass fkFreeBondMarginal
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : P z
  · simp [hz]
  · simp only [ite_eq_right hz]
    unfold fkJointWeight
    split_ifs
    · exact fkBondWeight_nonneg J hJ _
    · exact le_rfl

/-- After paying the true probability of bad FK geometry, the remaining
probability of a closed neighboring-block seam edge is the conditional
weighted cluster-color tail. This statement applies before any mesh
limit and never substitutes independent time-zero spins. -/
theorem orderedFKTwoBlockColor_fail_le_geometry (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (blocks : Bool → Finset X) (query : X → V)
    (G : (E → Bool) → Prop) (a B D : ℝ) (ha : 0 ≤ a) (hD : 0 < D)
    (hG : ∀ w, G w → ∃ (W : Quotient (fkClusterSetoid s d w))
      (small : Quotient (fkClusterSetoid s d w) → Prop), ¬small W ∧
      (∀ t, B+a ≤ orderedBlockClusterOccupancy (blocks t)
        (fun x => Quotient.mk (fkClusterSetoid s d w) (query x)) W) ∧
      (∀ t, (∑ c, orderedCompetitorFiberWeight (blocks t)
        (fun x => Quotient.mk (fkClusterSetoid s d w) (query x)) W small c) ≤ B) ∧
      (∀ t, (∑ c, (orderedSmallFiberWeight (blocks t)
        (fun x => Quotient.mk (fkClusterSetoid s d w) (query x)) small c)^2) ≤ D)) :
    (∑ w, orderedFKClusterBadSpinMass s d J w (fun z => ¬∃ k : Bool, ∀ t,
      orderedBlockSpinLabels blocks (fun x => z (query x)) t = some k)) / fkFreePartition s d J ≤
    fkFreeAverage s d J (fun w => if G w then 0 else 1) + 4*Real.exp (-a^2/(2*D)) := by
  classical
  let ε := 4*Real.exp (-a^2/(2*D))
  let P := fun z : V → Bool => ¬∃ k : Bool, ∀ t, orderedBlockSpinLabels blocks (fun x => z (query x)) t = some k
  let W := fkFreeBondMarginal s d J
  have he : 0 ≤ ε := by dsimp [ε]; positivity
  have hUb (w) : orderedFKClusterBadSpinMass s d J w P ≤ (if G w then 0 else W w) + ε*W w := by
    by_cases hw : G w
    · obtain ⟨C,small,hC,hB,hL,hD'⟩ := hG w hw
      simpa only [hw,ite_true,zero_add] using
        orderedFKTwoBlockColor_fail_fixed_geometry s d J hJ w blocks query C small hC a B D ha hD hB hL hD'
    · simp only [hw,ite_false]
      exact (orderedFKClusterBadSpinMass_le_marginal s d J hJ w P).trans
        (le_add_of_nonneg_right (mul_nonneg he (fkFreeBondMarginal_nonneg s d J hJ w)))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (E → Bool))) (fun w _ => hUb w)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  calc
    _ ≤ ((∑ w : E → Bool, if G w then 0 else W w) + ε*fkFreePartition s d J) / fkFreePartition s d J :=
      div_le_div_of_nonneg_right hsum (fkFreePartition_pos s d J hJ).le
    _ = _ := by
      rw [add_div,mul_div_assoc,div_self (fkFreePartition_pos s d J hJ).ne',mul_one]
      unfold fkFreeAverage
      congr 1
      apply congrArg (· / fkFreePartition s d J)
      apply Finset.sum_congr (by ext w; simp)
      intro w _
      by_cases hw : G w <;> simp [hw,W]

end TFIMCKG
