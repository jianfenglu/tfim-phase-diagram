module

public import TFIMCKG.NewResults.Promotion.ThinPair
public import TFIMCKG.NewResults.Promotion.Support
public import TFIMCKG.NewResults.Skeleton.Empty

/-!
# Averaging two independent thinnings

Appendix J.3.3, L5012–5015. The test on the retained families only
depends on the two lists of charged components. The thinning identity
therefore sums over every completion of the two ordinary parity graphs.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

section Pair

variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V) (J : E → ℝ) (p : E → Bool)

theorem skeletonMass_pair_thinning (f : Finset (E → Bool) → Finset (E → Bool) → ℝ) :
    let μ := skeletonMass s d J p
    let C := fun P => chargedShapes s d P p
    let ρ := cycleMass s d J
    (∑ t, iidMass μ t * fairSubsets (fun A => fairSubsets (f A) t.2) t.1) =
      (∑ P, ∑ Q, ρ P * ρ Q * f (C P) (C Q)) / (∑ P, ρ P)^2 := by
  intro μ C ρ
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [iidMass]
  have h₁ (B) : (∑ A, μ A * μ B * fairSubsets (fun X => fairSubsets (f X) B) A) =
      μ B * ((∑ P, ρ P * fairSubsets (f (C P)) B) / ∑ P, ρ P) := by
    rw [← skeletonMass_thinning s d J p (fun X => fairSubsets (f X) B),mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [mul_comm (μ A),mul_assoc]
  have h₂ (X) : ∑ B, μ B * fairSubsets (f X) B =
      (∑ Q, ρ Q * f X (C Q)) / ∑ Q, ρ Q :=
    skeletonMass_thinning s d J p (f X)
  simp_rw [h₁]
  simp only [← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  simp_rw [mul_left_comm (μ _) (ρ _)]
  simp only [← mul_sum,h₂,← mul_div_assoc,← sum_div]
  simp only [mul_sum,mul_assoc]
  ring

theorem skeletonMass_pair_le [DecidableEq V] [inst : DecidableEq E] (hJ : 0 ≤ J)
    (f : Finset (E → Bool) → Finset (E → Bool) → ℝ)
    (hf : ∀ P Q, f (chargedShapes s d P p) (chargedShapes s d Q p) ≤
      ∑ ω, reserveWeight J ω *
        (if supportNeutral s d (exteriorSpinXor P Q) (P ⊔ Q ⊔ ω) p then 1 else 0)) :
    let μ := skeletonMass s d J p
    (∑ t, iidMass μ t * fairSubsets (fun A => fairSubsets (f A) t.2) t.1) ≤
      sheetPartition s d J p 0 0 / Real.exp (2 * fieldLogZ s d J 0) := by
  rw [Subsingleton.elim inst (fun a b : E => Classical.propDecidable (a = b))] at hf ⊢
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  intro μ
  refine (skeletonMass_pair_thinning s d J p f).trans_le ?_
  rw [← pooledMean_neutral]
  simp only [pooledMean,LinearMap.coe_mk,AddHom.coe_mk]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine sum_le_sum fun P _ => sum_le_sum fun Q _ => ?_
  exact mul_le_mul_of_nonneg_left (hf P Q)
    (mul_nonneg (cycleMass_nonneg s d _ hJ P) (cycleMass_nonneg s d _ hJ Q))

end Pair

variable {w h M : ℕ} {K g : ℝ}

theorem unshiftedFlagMass_le_neutral (K : ℝ) (hg : 0 < g) (P Q : CylinderShape w h M) :
    let s := graphFKSrc (M := M) (cylinderSrc (w := w) (h := h))
    let d := graphFKDst (M := M) (cylinderDst (w := w) (h := h))
    let p := transverseSwap w h M
    let t : SkeletonPair w h M := (chargedShapes s d P p, chargedShapes s d Q p)
    let J := graphFKCoupling (V := CylinderVertex w h) M (cylinderCoupling (w := w) (h := h) K K K) g
    unshiftedFlagMass (Real.exp (-4*g)) t ≤
      ∑ ω, reserveWeight J ω *
        (if supportNeutral s d (exteriorSpinXor P Q) (P ⊔ Q ⊔ ω) p then 1 else 0) := by
  intro s d p t J
  let F := FlagsEven (fun (v : ListedVertex t) x => visitsRod x (listedShape t v)) univ
  have he := reserveWeight_fullRodFlags hg M (cylinderCoupling (w := w) (h := h) K K K)
    (fun z => if F z then (1:ℝ) else 0)
  change flagMass (Real.exp (-4*g)) F ≤ _
  unfold flagMass orderedMeasuredEventMass
  rw [Subsingleton.elim (fun a b : CylinderVertex w h => Classical.propDecidable (a=b))
    (inferInstance : DecidableEq (CylinderVertex w h))]
  have hu : (∑ ω, reserveWeight J ω * (if F (fullRodFlags ω) then 1 else 0)) =
      ∑ z, if F z then bernoulliProductMass (fun _ => Real.exp (-4*g)) z else 0 := by
    simpa only [mul_ite,mul_one,mul_zero] using he
  rw [← hu]
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (reserveWeight_nonneg _ _)
  split
  next h₁ =>
    rw [ite_eq_left (supportNeutral_of_flagsEven P Q ω h₁)]
  exact ite_nonneg zero_le_one le_rfl

theorem unshifted_skeleton_le_cover (hK : 0 ≤ K) (hg : 0 < g) (M w : ℕ)
    (hh : 1 ≤ h) :
    letI : Fintype (Finset (CylinderShape w h M)) := inferInstance
    let μ := transverseSkeleton K g M w h
    (∑ t, iidMass μ t * fairFlagSuccess (fun v x => visitsRod x (listedShape t v))
      (Real.exp (-4*g))) ≤ Real.exp (-coverLoss K g M w h) := by
  intro μ
  let s := graphFKSrc (M := M) (cylinderSrc (w := w) (h := h))
  let d := graphFKDst (M := M) (cylinderDst (w := w) (h := h))
  let p := transverseSwap w h M
  let J := graphFKCoupling (V := CylinderVertex w h) M (cylinderCoupling (w := w) (h := h) K K K) g
  have hJ : 0 ≤ J := graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK)
  have he := skeletonMass_pair_le s d J p hJ
    (fun A B => unshiftedFlagMass (Real.exp (-4*g)) (A,B))
    (unshiftedFlagMass_le_neutral K hg)
  dsimp only [s,d,J,p] at he
  rw [sheetPartition_transverseSwap_eq_exp hh,cylinderLogZ_swap K g K K M (h+h) w] at he
  rw [coverLoss,neg_sub,Real.exp_sub]
  simp_rw [fairFlagSuccess_listedShape]
  exact he

end TFIMCKG
