module

public import TFIMCKG.NewResults.Skeleton.Tails
public import TFIMCKG.NewResults.Lift.Mean
public import TFIMCKG.NewResults.Bootstrap.Transverse
public import TFIMCKG.NewResults.Transfer.Target

/-!
# Empty skeleton and the transverse cover

Appendix J.2.2, L4887–4892. Two independent parity graphs with no
charged components keep zero aggregate charge in each component after
their union and the addition of arbitrary reserve edges.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V)
  {P R : E → Bool} (p : E → Bool)

private theorem coloring_sum_zero (h : chargedCount s d P p = 0)
    {c : V → Bool} (hc : fkColorCompatible s d P c) :
    (∑ e, binaryBit (P e) * binaryBit (p e) * binaryBit (c (s e))) = 0 := by
  have hi (i : OddPart s d P) : partCharge s d P p i = 0 := by
    by_contra he
    have hp : 0 < chargedCount s d P p :=
      Fintype.card_pos_iff.mpr ⟨⟨i,he⟩⟩
    exact hp.ne' h
  let a := binaryBit ∘ fkClusterColorEquiv s d P ⟨c,hc⟩
  exact (partCharge_sum s d P p a).symm.trans
    (Finset.sum_eq_zero fun i _ => by rw [hi,zero_mul])

theorem supportNeutral_of_chargedCount_zero (hP : chargedCount s d P p = 0)
    (hR : chargedCount s d R p = 0) (ω : E → Bool) :
    supportNeutral s d (exteriorSpinXor P R) (P ⊔ R ⊔ ω) p := by
  intro c hc
  have hp : fkColorCompatible s d P c := fun e he => hc e (by simp [he])
  have hr : fkColorCompatible s d R c := fun e he => hc e (by simp [he])
  simp only [exteriorSpinXor,binaryBit_xor,add_mul,Finset.sum_add_distrib,
    coloring_sum_zero s d p hP hp,coloring_sum_zero s d p hR hr,add_zero]

variable [DecidableEq V] {J : E → ℝ}

theorem skeletonMass_half_sq_le [inst : DecidableEq E] (hJ : 0 ≤ J) :
    (∑ F, skeletonMass s d J p F * (1/2 : ℝ)^F.card)^2 ≤
      sheetPartition s d J p 0 0 / Real.exp (2 * fieldLogZ s d J 0) := by
  rw [Subsingleton.elim inst (fun a b : E => Classical.propDecidable (a = b))]
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  rw [skeletonMass_half,div_pow,← pooledMean_neutral]
  simp only [pooledMean,LinearMap.coe_mk,AddHom.coe_mk]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [sq,orderedMeasuredEventMass,Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun R _ => ?_
  by_cases h : chargedCount s d P p = 0 ∧ chargedCount s d R p = 0
  · simp [h.1,h.2,supportNeutral_of_chargedCount_zero s d p h.1 h.2,sum_reserveWeight]
  have h₀ : 0 ≤ cycleMass s d J P * cycleMass s d J R * ∑ ω, reserveWeight J ω *
      (if supportNeutral s d (exteriorSpinXor P R) (P ⊔ R ⊔ ω) p then (1:ℝ) else 0) :=
    mul_nonneg (mul_nonneg (cycleMass_nonneg _ _ _ hJ _) (cycleMass_nonneg _ _ _ hJ _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (reserveWeight_nonneg _ _)
        (ite_nonneg zero_le_one le_rfl))
  rcases not_and_or.mp h with hn|hn <;> simpa only [hn,↓reduceIte,zero_mul,mul_zero] using h₀

/-- (J.5) with the height cover, on the same mesh as the parity weights. -/
theorem skeletonMass_half_sq_le_cover {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g)
    (M w : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    let μ := skeletonMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g) (transverseSwap w h M)
    (∑ F, μ F * (1/2 : ℝ)^F.card)^2 ≤ Real.exp (-coverLoss K g M w h) := by
  have H := skeletonMass_half_sq_le (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (transverseSwap w h M) (graphFKCoupling_nonneg M _ g hg (cylinderCoupling_nonneg hK hK hK))
  rw [sheetPartition_transverseSwap_eq_exp hh,cylinderLogZ_swap K g K K M (h+h) w] at H
  dsimp only
  rw [coverLoss,neg_sub,Real.exp_sub]
  exact H

end TFIMCKG
