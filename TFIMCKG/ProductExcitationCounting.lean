module
public import TFIMCKG.ProductVacuumColumn

/-! Ball-overlap and excitation-shell bounds with the concrete square-lattice
geometry. A coefficient's support is the set of excited reference sites. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators
variable {L : ℕ} {σ : Type*} [Fintype σ]

/-- Weight of all locally excited product-basis coefficients. -/
def excitationHitMass (R : σ→Finset (Site L)) (s : Finset (Site L)) (y : σ→ℂ) : ℝ :=
  ∑i, if Disjoint (R i) s then 0 else ‖y i‖^2

/-- Quadratic form of the product number operator in a product excitation
basis. This is the expectation of the number, not the probability of *any*
excitation or the volume times that probability. -/
def excitationNumberMass (R : σ→Finset (Site L)) (y : σ→ℂ) : ℝ :=
  ∑i,(R i).card*‖y i‖^2

theorem excitation_anchor_card (b : Boundary) (r : ℕ) (S : Finset (Site L)) :
    (Finset.univ.filter fun x=>¬Disjoint S (spinLightConeBall b x r)).card ≤ S.card*(2*r+1)^2 := by
  classical
  apply (Finset.card_le_card (t:=S.biUnion (fun z=>spinLightConeBall b z r)) ?_).trans
    (Finset.card_biUnion_le_card_mul S (fun z=>spinLightConeBall b z r) _ (fun z _=>card_spinLightConeBall_le_square b z r))
  intro x hx
  obtain ⟨z,hz,hxz⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hx).2
  apply Finset.mem_biUnion.mpr ⟨z,hz,?_⟩
  rw [mem_spinLightConeBall_iff_dist,SimpleGraph.dist_comm]
  exact (mem_spinLightConeBall_iff_dist b x z r).mp hxz

theorem excitation_sum_hit_mass_le (b : Boundary) (r : ℕ) (R : σ→Finset (Site L)) (y : σ→ℂ) :
    ∑ x,excitationHitMass R (spinLightConeBall b x r) y ≤ (2*(r:ℝ)+1)^2 * excitationNumberMass R y := by
  classical
  unfold excitationHitMass excitationNumberMass
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let s := Finset.univ.filter (fun x=>¬Disjoint (R i) (spinLightConeBall b x r))
  have h : (s.card:ℝ)≤((R i).card:ℝ)*(2*(r:ℝ)+1)^2 := by exact_mod_cast excitation_anchor_card b r (R i)
  calc
    _ = ∑ _∈s,‖y i‖^2 := by simp only [s,Finset.sum_filter,ite_not]
    _ = (s.card:ℝ)*‖y i‖^2 := by simp
    _ ≤ (((R i).card:ℝ)*(2*(r:ℝ)+1)^2)*‖y i‖^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

/-- Squared norms of a layer of arbitrary coefficient masks. No factor
counting system size, Hilbert dimension, or Kraus rank is introduced. -/
theorem excitation_shell_mass_le (b : Boundary) (r : ℕ) (R : σ→Finset (Site L)) (y : σ→ℂ)
    (P : Site L→σ→Prop) [∀ x,DecidablePred (P x)]
    (h : ∀x i,P x i → ¬Disjoint (R i) (spinLightConeBall b x r)) :
    ∑x,excitationVectorMass (fun i=>if P x i then y i else 0) ≤
      (2*(r:ℝ)+1)^2*excitationNumberMass R y := by
  apply le_trans _ (excitation_sum_hit_mass_le b r R y)
  apply Finset.sum_le_sum; intro x _
  apply Finset.sum_le_sum; intro i _
  by_cases hp : P x i
  · simp [hp,h x i hp]
  · simp only [hp,ite_false,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
    split <;> positivity

end TFIMCKG
