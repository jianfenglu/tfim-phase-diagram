module

public import TFIMCKG.NewResults.Lane.Simultaneous
public import TFIMCKG.NewResults.Anchor.Scale

/-!
# Comparing the joint anchor with the simultaneous crossings

Appendix J.8.4, p. 138, L5347–5349. A bad simultaneous test is
charged to the ordinary FK marginal. On the remaining joint event
the initial parity graph determines the same two physical targets
and mask for every relevant augmentation.
-/

public noncomputable section
namespace TFIMCKG.Lane
open Finset
open scoped Classical

theorem Likely.remove {V E : Type} [Fintype E] [Fintype V]
    {s d : E → V} {J : E → ℝ} {c : ℝ} {A : (E → Bool) → Prop}
    (h : Likely s d J A c) (hJ : 0 ≤ J)
    (F : (E → Bool) → (E → Bool) → Prop) :
    augmentedParityMass s d J F ≤
      augmentedParityMass s d J (fun P U => F P U ∧ A U) + c := by
  unfold Likely at h
  rw [← cycleMass_augment_eq_fkFreeAverage s d hJ] at h
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [augmentedParityMass,augmentedParityMass,← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (sum_cycleMass_pos s d J).le
  apply sum_le_sum
  intro P _
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => ?_) (cycleMass_nonneg _ _ _ hJ _)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (bernoulliProductMass_nonneg _ (tanh_mem_Icc_of_nonneg hJ) _)
  by_cases h₁ : F P (P ⊔ ω) <;> by_cases h₂ : A (P ⊔ ω) <;> simp [h₁,h₂]

variable {L M N m n a b d r : ℕ} [NeZero L] {K g ε : ℝ}

theorem joint_upper [NeZero (a+b+a)] (hK : 0 ≤ K) (hg : 0 < g)
    (hN : L = N*d) (hL : L = 12*a) (ha : 40*d ≤ a) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hr : 20*d ≤ r) (hd : 6*(n*b) ≤ d) (hm : (6*m)*(n*b) ≤ d)
    (ht : ∀ z : CylinderVertex L L, ∀ j, armTestFailure a b M z j K g < ε) :
    let p := Real.exp (-2*g)
    let s := graphFKSrc (M := M) (cylinderSrc (w := L) (h := L))
    let t := graphFKDst (M := M) (cylinderDst (w := L) (h := L))
    let J := graphFKCoupling (V := CylinderVertex L L) M
      (cylinderCoupling (w := L) (h := L) K K K) g
    augmentedParityMass s t J (fun P U => PhysicalSpan r P ∧
      FlatBoth s t (transverseSwap L L M) (horizontalSwap L L M) U) ≤
        2*(1-p)^m+(1-p^2)^m + listCost N m n K g ε := by
  intro p s t J
  have hw : 1 ≤ n*b := Nat.mul_pos hn hb
  have h₁ : 50*d ≤ L := by omega
  have hj : 0 ≤ J := meshNonneg hK hg
  have h := simultaneous N m hK hg hL ha hb hn hd hm ht
  refine (h.remove hj _).trans (add_le_add ?_ le_rfl)
  apply augmentedParityMass_twoTarget cylinderSrc cylinderDst
    (cylinderCoupling_nonneg hK hK hK) hg m
  rintro P ⟨_,_,⟨hp,_⟩,_⟩
  obtain ⟨j,X,Y,hT⟩ := select (by omega) hN h₁ hr hp
  exact ⟨X,Y,_,hT.covers,fun U hle hu => hu.2.failure h₁ hd hw hm hT hle hu.1.2⟩

end TFIMCKG.Lane
