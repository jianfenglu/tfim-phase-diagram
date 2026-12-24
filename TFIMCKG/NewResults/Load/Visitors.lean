module

public import TFIMCKG.NewResults.Load.Edges
public import TFIMCKG.NewResults.Load.Rod
public import TFIMCKG.NewResults.Load.Binomial
public import TFIMCKG.NewResults.Skeleton.Critical
import TFIMCKG.DisorderedPathBridgeExact

/-!
# Uniform binomial moments of rod visits

Appendix J.2.4, L4912. Couplings can be reduced arbitrarily, including
zeroing all bonds incident on a set of removed vertices. The selected
rod for each independent draw can be different.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem skeletonMass_choose_filter {V E : Type} [Fintype V] [Fintype E]
    [inst : DecidableEq E] (s d : E → V) (J : E → ℝ) (p : E → Bool)
    (A : (E → Bool) → Prop) (r : ℕ) :
    ∑ F, skeletonMass s d J p F * (F.filter A).card.choose r =
      (2:ℝ)^r * ∑ Q, (cycleMass s d J Q / ∑ R, cycleMass s d J R) *
        ((chargedShapes s d Q p).filter A).card.choose r := by
  rw [Subsingleton.elim inst (fun a b : E => Classical.propDecidable (a = b))]
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  let f (S : Finset (E → Bool)) := (((S.filter A).card.choose r : ℕ) : ℝ)
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  rw [← skeletonMass_thinning s d J p f,Finset.mul_sum]
  exact Finset.sum_congr rfl fun F _ => by
    rw [mul_left_comm,show 2^r * fairSubsets f F = f F from fairSubsets_choose_filter F A r]

variable {w h M : ℕ} {K g : ℝ}

abbrev CylinderShape (w h M : ℕ) :=
  GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → Bool

def rodVisitors (x : CylinderVertex w h) (F : Finset (CylinderShape w h M)) : ℕ :=
  (F.filter (visitsRod x)).card

def meshSkeleton (w h M : ℕ) (J : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → ℝ) :=
  skeletonMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) J (transverseSwap w h M)

variable {J J' : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → ℝ}

theorem chargedShapes_rodVisitors (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hle : J ≤ graphFKCoupling M (cylinderCoupling K K K) g)
    (x : CylinderVertex w h) (r : ℕ) :
    let s := graphFKSrc (M := M) (cylinderSrc (w := w) (h := h))
    let d := graphFKDst (M := M) (cylinderDst (w := w) (h := h))
    ∑ Q, (cycleMass s d J Q / ∑ R, cycleMass s d J R) *
      (rodVisitors x (chargedShapes s d Q (transverseSwap w h M))).choose r ≤
        (4*K)^r / (r.factorial : ℝ) := by
  intro s d
  let u := K / ((M+1:ℕ):ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  have hb (e) (he : e ∈ spatialIncident M x) : Real.tanh (J e) ≤ u := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact ((div_le_iff₀ (Real.cosh_pos _)).mpr (disordered_sinh_le_mul_cosh (hJ e))).trans
      ((hle e).trans_eq (graphFKCoupling_of_mem_spatialIncident K g he))
  refine (chargedShapes_choose_filter s d hJ (transverseSwap w h M) _ hu hb (visitsRod x)
    (fun _ _ hP => (visitsRod_iff_exists_spatialIncident x hP).mp) r).trans ?_
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ r) (by positivity)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_spatialIncident_le M x)) hu).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem meshSkeleton_rodVisitors (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hle : J ≤ graphFKCoupling M (cylinderCoupling K K K) g)
    (x : CylinderVertex w h) (r : ℕ) :
    ∑ F, meshSkeleton w h M J F * (rodVisitors x F).choose r ≤
      (8*K)^r / (r.factorial : ℝ) := by
  unfold meshSkeleton rodVisitors
  rw [skeletonMass_choose_filter]
  refine (mul_le_mul_of_nonneg_left (chargedShapes_rodVisitors hK hJ hle x r)
    (by positivity : 0 ≤ (2:ℝ)^r)).trans_eq ?_
  rw [← mul_div_assoc,← mul_pow,← mul_assoc]
  norm_num

theorem meshSkeleton_pair_rodVisitors (hK : 0 ≤ K) (hJ : 0 ≤ J) (hJ' : 0 ≤ J')
    (hle : J ≤ graphFKCoupling M (cylinderCoupling K K K) g)
    (hle' : J' ≤ graphFKCoupling M (cylinderCoupling K K K) g)
    (x y : CylinderVertex w h) (r : ℕ) :
    letI : Fintype (Finset (CylinderShape w h M)) := inferInstance
    ∑ t : _ × _, (meshSkeleton w h M J t.1 * meshSkeleton w h M J' t.2) *
      (rodVisitors x t.1 + rodVisitors y t.2).choose r ≤
        (16*K)^r / (r.factorial : ℝ) := by
  rw [show (16:ℝ)*K = 8*K + 8*K by ring]
  exact choose_pair_le (skeletonMass_nonneg _ _ _ _ hJ) (skeletonMass_nonneg _ _ _ _ hJ')
    (by positivity) (by positivity) (meshSkeleton_rodVisitors hK hJ hle x)
    (meshSkeleton_rodVisitors hK hJ' hle' y) r

end TFIMCKG
