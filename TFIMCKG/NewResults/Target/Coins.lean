module

public import TFIMCKG.NewResults.Target.Bound
public import TFIMCKG.NewResults.Anchor.Flat

/-!
# Two physical targets fixed by the parity graph

Appendix J.7.5, pp. 133–134, L5264–5273. The subdomain is an arbitrary
mask on the timed edges. Only the temporal bonds on the two projections
have to be available. The fixed graph Q can already occupy any of them.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {R E : Type} {M : ℕ} (s d : E → R)
    (X Y : Set (GraphFKVertex R M)) (D : GraphFKEdge R E M → Bool)

/-- All time edges on the projected targets belong to the domain. -/
def coversTargets : Prop :=
  ∀ a ∈ targetRods X ∪ targetRods Y, ∀ t, D (.inr (a,t)) = true

variable {X Y D}

theorem coversTargets.mask (hc : coversTargets X Y D)
    (Q ω : GraphFKEdge R E M → Bool) (φ : R → Bool) :
    (Q ⊔ (ω ⊔ saturated (targetRods X ∪ targetRods Y) φ)) ⊓ D =
      targetGraph X Y ((Q ⊔ ω) ⊓ D) φ := by
  have hu : saturated (targetRods X ∪ targetRods Y) φ ≤ D := by
    rintro (e|⟨a,t⟩)
    · exact bot_le
    exact Bool.le_iff_imp.mpr fun he => hc a ((saturated_inr _ _ _ _).mp he).1 t
  rw [← sup_assoc,inf_sup_right,inf_eq_left.mpr hu]

/-- At zero transverse field there is no temporal obstruction. -/
theorem pairBudget.connection_of_complete {U : GraphFKEdge R E M → Bool}
    (hc : coversTargets X Y U) {m : ℕ} (hm : 0 < m) (h : pairBudget s d X Y U m) :
    PortConnection (graphFKSrc s) (graphFKDst d) X Y U := by
  obtain ⟨a,b,⟨⟨⟨u,t⟩,hu,rfl⟩,⟨⟨v,t'⟩,hv,rfl⟩,i,j,hp⟩,_⟩ := h ∅ (by simpa)
  have ha : u ∈ targetRods X := ⟨(u,t),hu,rfl⟩
  have hb : v ∈ targetRods Y := ⟨(v,t'),hv,rfl⟩
  exact ⟨(u,t),hu,(v,t'),hv,.trans _ _ _ (completeRod_connected s d U (hc u (Or.inl ha)) t i)
    (.trans _ _ _ hp (completeRod_connected s d U (hc v (Or.inr hb)) j t'))⟩

variable [Fintype R] [Fintype E] {J : E → ℝ} {g : ℝ}

/-- Equation (J.31) conditional on any fixed Q, including arbitrary
overlaps between Q and the new temporal coins. -/
theorem twoTarget_bound (hJ : 0 ≤ J) (hg : 0 < g) (hc : coversTargets X Y D)
    (Q : GraphFKEdge R E M → Bool) (m : ℕ) :
    let p := Real.exp (-2*g)
    orderedMeasuredEventMass
      (bernoulliProductMass (Real.tanh ∘ graphFKCoupling (V := R) M J g))
      (fun ω => twoTargetFailure s d X Y m ((Q ⊔ ω) ⊓ D)) ≤ 2*(1-p)^m+(1-p^2)^m := by
  intro p
  have hp : p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith only [hg])⟩
  obtain ⟨w,hw,hw₁,he⟩ := exists_targetBase M J hJ hg (targetRods X ∪ targetRods Y)
  let F (ω) := if twoTargetFailure s d X Y m ((Q ⊔ ω) ⊓ D) then (1:ℝ) else 0
  have hh := he F
  simp only [F,hc.mask,mul_ite,mul_one,mul_zero] at hh
  rw [orderedMeasuredEventMass,hh]
  refine (sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
    (flagMass_twoTarget s d X Y ((Q ⊔ ω) ⊓ D) hp m) (hw ω))).trans_eq ?_
  rw [← sum_mul,hw₁,one_mul]

/-- Average the conditional inequality. A single choice of the two
target sets and the domain must work for every augmentation of Q. -/
theorem augmentedParityMass_twoTarget (hJ : 0 ≤ J) (hg : 0 < g) (m : ℕ)
    (F : (GraphFKEdge R E M → Bool) → (GraphFKEdge R E M → Bool) → Prop)
    (h : ∀ Q, (∃ U, Q ≤ U ∧ F Q U) →
      ∃ X Y D, coversTargets X Y D ∧
        ∀ U, Q ≤ U → F Q U → twoTargetFailure s d X Y m (U ⊓ D)) :
    let p := Real.exp (-2*g)
    augmentedParityMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) F ≤
      2*(1-p)^m+(1-p^2)^m := by
  intro p
  let K := graphFKCoupling (V := R) M J g
  have hK : 0 ≤ K := graphFKCoupling_nonneg M J g hg hJ
  have hμ : 0 ≤ bernoulliProductMass (Real.tanh ∘ K) :=
    bernoulliProductMass_nonneg _ (tanh_mem_Icc_of_nonneg hK)
  rw [augmentedParityMass,div_le_iff₀ (sum_cycleMass_pos _ _ _),mul_comm (_ + _) _, sum_mul]
  refine sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left ?_ (cycleMass_nonneg _ _ _ hK Q)
  simp only [mul_ite,mul_one,mul_zero]
  by_cases he : ∃ U, Q ≤ U ∧ F Q U
  · obtain ⟨X,Y,D,hD,ht⟩ := h Q he
    refine le_trans ?_ (twoTarget_bound s d hJ hg hD Q m)
    rw [Subsingleton.elim (fun a b : GraphFKEdge R E M => Classical.propDecidable (a = b))
      (inferInstance : DecidableEq (GraphFKEdge R E M))]
    exact orderedMeasuredEventMass_mono (bernoulliProductMass (Real.tanh ∘ K)) hμ
      (A := fun ω => F Q (Q ⊔ ω)) (fun ω hω => ht (Q ⊔ ω) le_sup_left hω)
  have hn (ω) : ¬ F Q (Q ⊔ ω) := fun hω => he ⟨_,le_sup_left,hω⟩
  simp only [hn,↓reduceIte,sum_const_zero]
  have hp : p ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hg])
  have hp' := sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le hp (n := 2))
  have := sub_nonneg.mpr hp
  positivity

end TFIMCKG
