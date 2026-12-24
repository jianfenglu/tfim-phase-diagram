module

public import TFIMCKG.NewResults.Anchor.Marginal
public import TFIMCKG.NewResults.Anchor.Flat
public import TFIMCKG.NewResults.Winding.Critical

/-!
# A flat support with a large first-parity excursion

Appendix J.8.2. Both compatibility events concern the same FK support.
The passage is witnessed in the first parity graph itself.
-/

public noncomputable section
namespace TFIMCKG
open Filter Finset
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) {J : E → ℝ}

theorem augmentedParityMass_mono (hJ : 0 ≤ J)
    {F G : (E → Bool) → (E → Bool) → Prop} (h : ∀ P U, F P U → G P U) :
    augmentedParityMass s d J F ≤ augmentedParityMass s d J G := by
  unfold augmentedParityMass
  refine div_le_div_of_nonneg_right (sum_le_sum fun P _ => ?_)
    (sum_nonneg fun P _ => cycleMass_nonneg s d J hJ P)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => ?_) (cycleMass_nonneg _ _ _ hJ _)
  apply mul_le_mul_of_nonneg_left _ (bernoulliProductMass_nonneg _ (tanh_mem_Icc_of_nonneg hJ) ω)
  split
  next hp => rw [ite_eq_left (h _ _ hp)]
  exact ite_nonneg zero_le_one le_rfl

theorem augmentedParityMass_flatBoth [Fintype V] [DecidableEq V] [inst : DecidableEq E] (hJ : 0 ≤ J)
    (p q : E → Bool) (F : (E → Bool) → Prop) :
    signedRatio s d J p * signedRatio s d J q -
      orderedMeasuredEventMass (cycleMass s d J) (fun P => ¬ F P) /
        (∑ P, cycleMass s d J P) ≤
      augmentedParityMass s d J (fun P U => F P ∧ FlatBoth s d p q U) := by
  rw [Subsingleton.elim inst (fun a b => Classical.propDecidable (a = b))]
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  refine le_trans (sub_le_sub ?_ le_rfl) (augmentedParityMass_remove s d hJ F
    (FlatBoth s d p q))
  exact (signedRatio_mul_le_flatBoth s d hJ p q).trans_eq
    (cycleMass_augment_eq_fkFreeAverage s d hJ (fun U => if FlatBoth s d p q U then 1 else 0)).symm

theorem critical_flat_passage_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ (δ : ℝ) (A : ℕ), 0 < δ ∧ 5 ≤ A ∧ ∀ L : ℕ, A ≤ L → ∀ᶠ M in atTop,
      let s := graphFKSrc (M := M) (cylinderSrc (w := L) (h := L))
      let t := graphFKDst (M := M) (cylinderDst (w := L) (h := L))
      let J := graphFKCoupling (V := CylinderVertex L L) M (cylinderCoupling (w := L) (h := L) K K K) g
      δ ≤ augmentedParityMass s t J (fun P U =>
        SeamPassage s t (horizontalRowSeam L L M (L/A)) (horizontalRowSeam L L M L) P ∧
        FlatBoth s t (transverseSwap L L M) (horizontalSwap L L M) U) := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨C,_,hc⟩ := critical_square_estimates hBG g hg
  let δ := Real.exp (-C) * Real.exp (-C) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A,hA,ha⟩ := critical_seamPassage_of_inputs hBG g hg hδ
  refine ⟨δ,A,hδ,hA,fun L hL => ?_⟩
  filter_upwards [hc L,ha L hL] with M hm he
  intro s t J
  have hJ : 0 ≤ J := graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK)
  refine le_trans ?_ (augmentedParityMass_flatBoth s t hJ (transverseSwap L L M)
    (horizontalSwap L L M)
    (SeamPassage s t (horizontalRowSeam L L M (L/A)) (horizontalRowSeam L L M L)))
  obtain ⟨hp,hq,_⟩ := signedRatio_rectangle K g M L L
  rw [hp,hq]
  have h : Real.exp (-C) ≤ Real.exp (-seamLoss K g K M L L) :=
    Real.exp_le_exp.mpr (neg_le_neg (hm L (by omega) le_rfl).2)
  refine le_trans ?_ (sub_le_sub (mul_self_le_mul_self (Real.exp_pos _).le h) he.le)
  unfold δ
  exact le_of_eq (by ring)

end TFIMCKG
