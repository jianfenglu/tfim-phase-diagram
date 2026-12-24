module

public import TFIMCKG.NewResults.Skeleton.Admissible
public import TFIMCKG.NewResults.Mask.Bonds
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Deleting bonds away from a fixed component

Appendix J.2.3, L4901–4904. In the parity expansion the products of
coshes cancel pointwise from the supermodular inequality. This compares
the relative weights of any induced subgraph before and after deletion.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) {J K : E → ℝ}

theorem cycleMass_mono (hK : 0 ≤ K) (hKJ : K ≤ J) (P : E → Bool) :
    cycleMass s d K P ≤ cycleMass s d J P := by
  rw [cycleMass_eq,cycleMass_eq]
  split
  · refine Finset.prod_le_prod₀ (fun e _ => ite_nonneg ?_ zero_le_one) (fun e _ => ?_)
    · rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (hK e)) (Real.cosh_pos _).le
    split
    · apply (Real.artanh_le_artanh_iff
        ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩
        ⟨Real.neg_one_lt_tanh _,Real.tanh_lt_one _⟩).mp
      rw [Real.artanh_tanh,Real.artanh_tanh]
      exact hKJ e
    exact le_rfl
  · exact le_rfl

variable [Fintype V] [DecidableEq V]

theorem sum_cycleMass_supermodular (hK : 0 ≤ K) (hJ : 0 ≤ J) :
    (∑ Q, cycleMass s d K Q) * (∑ Q, cycleMass s d J Q) ≤
      (∑ Q, cycleMass s d (K ⊓ J) Q) * (∑ Q, cycleMass s d (K ⊔ J) Q) := by
  have hc : (∏ e, Real.cosh ((K ⊓ J) e)) * ∏ e, Real.cosh ((K ⊔ J) e) =
      (∏ e, Real.cosh (K e)) * ∏ e, Real.cosh (J e) := by
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rcases le_total (K e) (J e) with h|h
    · simp only [Pi.inf_apply,Pi.sup_apply,inf_eq_left.mpr h,sup_eq_right.mpr h]
    · simp only [Pi.inf_apply,Pi.sup_apply,inf_eq_right.mpr h,sup_eq_left.mpr h,mul_comm]
  have h := Real.exp_le_exp.mpr (fieldLogZ_bonds_zero_supermodular s d hK hJ)
  simp only [Real.exp_add,exp_fieldLogZ_eq_sum_cycleMass] at h
  have rearrange (a b c x y : ℝ) : a*b*x*(a*c*y) = (a^2*(b*c))*(x*y) := by ring
  rw [rearrange,rearrange,hc] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem induced_parity_ratio_antitone (hK : 0 ≤ K) (hKJ : K ≤ J) (A : Set V) :
    (∑ Q, cycleMass s d (simonInsideWeight s d A J) Q) / (∑ Q, cycleMass s d J Q) ≤
    (∑ Q, cycleMass s d (simonInsideWeight s d A K) Q) / (∑ Q, cycleMass s d K Q) := by
  let W := simonInsideWeight s d A J
  have hJ := hK.trans hKJ
  have hW : 0 ≤ W := fun e => ite_nonneg (hJ e) le_rfl
  have hw : W ≤ J := by
    intro e
    unfold W simonInsideWeight
    split
    · exact le_rfl
    · exact hJ e
  have hi : W ⊓ K = simonInsideWeight s d A K := by
    funext e
    simp only [Pi.inf_apply,W,simonInsideWeight]
    split
    · exact inf_eq_right.mpr (hKJ e)
    · exact inf_eq_left.mpr (hK e)
  have he := sum_cycleMass_supermodular s d hW hK
  rw [hi] at he
  rw [div_le_div_iff₀ (sum_cycleMass_pos s d J) (sum_cycleMass_pos s d K)]
  exact he.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun Q _ => cycleMass_mono s d (hW.trans le_sup_left)
      (sup_le hw hKJ) Q) (sum_cycleMass_pos _ _ _).le)

omit [Fintype V] [DecidableEq V] in
theorem cycleMass_eq_of_agree {P : E → Bool} (h : ∀ e, P e = true → K e = J e) :
    cycleMass s d J P = cycleMass s d K P := by
  rw [cycleMass_eq,cycleMass_eq]
  split
  · exact Finset.prod_congr rfl fun e _ => by
      cases he : P e
      · rfl
      · rw [h _ he]
  · rfl

/-- A fixed family that avoids deleted edges can only become more
likely to occur. The inclusion event makes no restriction on the residual shapes. -/
theorem skeletonMass_inclusion_mono (hK : 0 ≤ K) (hKJ : K ≤ J)
    (p : E → Bool) (F : Finset (E → Bool)) (ha : ∀ P ∈ F, ∀ e, P e = true → K e = J e) :
    orderedMeasuredEventMass (skeletonMass s d J p) (fun T => F ⊆ T) ≤
      orderedMeasuredEventMass (skeletonMass s d K p) (fun T => F ⊆ T) := by
  by_cases hf : ∃ Q, F ⊆ chargedShapes s d Q p
  · obtain ⟨Q,hq⟩ := hf
    rw [skeletonMass_inclusion s d J p hq,skeletonMass_inclusion s d K p hq,
      mul_div_assoc,mul_div_assoc,Finset.prod_congr (s₁ := F) rfl
        (show ∀ P ∈ F, 2 * cycleMass s d J P = 2 * cycleMass s d K P from
          fun P hp => congrArg (2 * ·) (cycleMass_eq_of_agree s d (ha P hp)))]
    exact mul_le_mul_of_nonneg_left (induced_parity_ratio_antitone s d hK hKJ _)
      (Finset.prod_nonneg fun P _ => mul_nonneg (by norm_num) (cycleMass_nonneg _ _ _ hK _))
  · refine le_trans (le_of_eq ?_) (orderedMeasuredEventMass_nonneg _
      (skeletonMass_nonneg _ _ _ _ hK) _)
    refine Finset.sum_eq_zero fun T _ => ?_
    split
    · rename_i ht
      by_contra h
      exact hf ⟨shapeUnion T,ht.trans (compatibleShapes_of_mass_ne_zero h).subset⟩
    · rfl

theorem skeletonMass_mem_mono (hK : 0 ≤ K) (hKJ : K ≤ J)
    (p P : E → Bool) (ha : ∀ e, P e = true → K e = J e) :
    orderedMeasuredEventMass (skeletonMass s d J p) (fun T => P ∈ T) ≤
      orderedMeasuredEventMass (skeletonMass s d K p) (fun T => P ∈ T) := by
  simpa using skeletonMass_inclusion_mono s d hK hKJ p {P} (by simpa using ha)

variable (x : V) {P : E → Bool}

omit [Fintype V] [DecidableEq V] in
theorem rootEdges_probability (J : E → ℝ) (hp : rootEdges s d P x = P) :
    orderedMeasuredEventMass (cycleMass s d J) (fun Q => rootEdges s d Q x = P) /
        (∑ Q, cycleMass s d J Q) =
      cycleMass s d J P * (∑ Q, cycleMass s d (afterRoot s d J x P) Q) /
        ∑ Q, cycleMass s d J Q := by
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv ((exteriorSpinXor_involutive P).toPerm _) _ _ fun Q => ?_
  rw [show ((exteriorSpinXor_involutive P).toPerm _) Q = exteriorSpinXor P Q from rfl]
  split
  next h =>
    have he := cycleMass_rootEdges s d J x Q
    simpa only [h] using he
  next h =>
    have hz : cycleMass s d (afterRoot s d J x P) (exteriorSpinXor P Q) = 0 := by
      by_contra hne
      have he := rootEdges_xor_of_cycleMass_ne_zero s d J x P hp hne
      rw [exteriorSpinXor_involutive P Q] at he
      exact h he
    rw [hz,mul_zero]

/-- Ordinary component comparison, with no charge requirement. Choose
the root x on the specified nonempty component. -/
theorem rootEdges_probability_mono (hp : rootEdges s d P x = P)
    (hK : 0 ≤ K) (hKJ : K ≤ J) (ha : ∀ e, P e = true → K e = J e) :
    orderedMeasuredEventMass (cycleMass s d J) (fun Q => rootEdges s d Q x = P) /
        (∑ Q, cycleMass s d J Q) ≤
    orderedMeasuredEventMass (cycleMass s d K) (fun Q => rootEdges s d Q x = P) /
        (∑ Q, cycleMass s d K Q) := by
  rw [rootEdges_probability s d x J hp,rootEdges_probability s d x K hp,
    cycleMass_eq_of_agree s d ha,mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (induced_parity_ratio_antitone s d hK hKJ _)
    (cycleMass_nonneg _ _ _ hK _)

end TFIMCKG
