module
public import TFIMCKG.EntropyFlowResidualTracks
public import TFIMCKG.ExteriorHeatVectorCoords
/-! Relate true matrix pair actions to the continuous-linear operator
on the original doubled Hilbert space, keeping Γ, m, H, and C aligned. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder ComplexOrder

variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]
variable {Q : Matrix n n ℂ}

def entropyFlowEuclideanMultiplier (m : Matrix n n ℂ) :
    EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n) :=
  (1/2:ℂ) • (exteriorMultiplier true m+exteriorMultiplier false m)

theorem entropyFlowEuclideanMultiplier_apply (m Y : Matrix n n ℂ) :
    entropyFlowEuclideanMultiplier m (gaussianVectorizeEquiv n Y) =
      gaussianVectorizeEquiv n (entropyTransportMultiplier m Y) := by
  unfold entropyFlowEuclideanMultiplier entropyTransportMultiplier
  simp only [smul_apply,add_apply,exteriorMultiplier_apply,
    ite_true,Bool.false_eq_true,ite_false,map_add,map_smul]

theorem entropyFlowEuclideanMultiplier_star (m : Matrix n n ℂ) (hm : m.IsHermitian) :
    star (entropyFlowEuclideanMultiplier m)=entropyFlowEuclideanMultiplier m := by
  have hs (e : Bool) : star (exteriorMultiplier e m)=exteriorMultiplier e m :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (exteriorMultiplier_symmetric e hm)
  unfold entropyFlowEuclideanMultiplier
  rw [star_smul,show star (exteriorMultiplier true m+exteriorMultiplier false m)=
    star (exteriorMultiplier true m)+star (exteriorMultiplier false m) from
      map_add ContinuousLinearMap.adjoint _ _,hs true,hs false]
  congr 1
  simp

def entropyFlowEuclideanStep (hQ : Q.IsHermitian) (p : j→Matrix n n ℂ)
    (t : ℝ) (o : Matrix n n ℂ) :
    EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n) :=
  let P := exteriorDoubledHeatEuclidean hQ p t
  let M := entropyFlowEuclideanMultiplier (entropyFlowSourcePartner hQ o)
  P*M-M*P

theorem entropyFlowEuclideanStep_apply (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀ x,(p x).IsHermitian)
    (t : ℝ) (ht : 0≤t) (o Y : Matrix n n ℂ) :
    let Φ := gaussianRegionalSemigroupCP hQ p hp t ht
    entropyFlowEuclideanStep hQ p t o (gaussianVectorizeEquiv n Y) =
      gaussianVectorizeEquiv n (entropyFlowRegionalStep hQ Φ.toContinuousLinearMap o Y) := by
  intro Φ
  let m := entropyFlowSourcePartner hQ o
  let P := exteriorDoubledHeatEuclidean hQ p t
  let M := entropyFlowEuclideanMultiplier m
  have hp' (A : Matrix n n ℂ) :
      P (gaussianVectorizeEquiv n A)=gaussianVectorizeEquiv n (entropyFlowPhysicalHeat hQ Φ.toContinuousLinearMap A) := by
    unfold P
    rw [exteriorDoubledHeatEuclidean_apply,←entropyFlowPhysicalHeat_eq_doubled hQ p hp t ht A]
  change P (M (gaussianVectorizeEquiv n Y))-M (P (gaussianVectorizeEquiv n Y))=_
  rw [entropyFlowEuclideanMultiplier_apply,hp',hp',entropyFlowEuclideanMultiplier_apply,←map_sub]
  rfl

theorem entropyFlowEuclideanStep_skew (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀ x,(p x).IsHermitian) (hn : ∀ x,‖p x‖≤1)
    (t : ℝ) (o : Matrix n n ℂ) (ho : o.IsHermitian) :
    star (entropyFlowEuclideanStep hQ p t o)=-entropyFlowEuclideanStep hQ p t o := by
  have hs : star (exteriorDoubledHeatEuclidean hQ p t)=exteriorDoubledHeatEuclidean hQ p t :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (exteriorDoubledHeatEuclidean_symmetric hQ p hp hn t)
  have hm := entropyFlowEuclideanMultiplier_star (entropyFlowSourcePartner hQ o)
    (entropyPartnerFilter_isHermitian hQ ho)
  let P := exteriorDoubledHeatEuclidean hQ p t
  let M := entropyFlowEuclideanMultiplier (entropyFlowSourcePartner hQ o)
  change star (P*M-M*P)=-(P*M-M*P)
  rw [show star (P*M-M*P)=star (P*M)-star (M*P) from
    map_sub ContinuousLinearMap.adjoint _ _,star_mul,star_mul,hs,hm,neg_sub]

theorem entropyFlowRegionalStep_preserves_hermitian (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀ x,(p x).IsHermitian)
    (t : ℝ) (ht : 0≤t) (o Y : Matrix n n ℂ) (ho : o.IsHermitian) (hY : Y.IsHermitian) :
    let Φ := gaussianRegionalSemigroupCP hQ p hp t ht
    (entropyFlowRegionalStep hQ Φ.toContinuousLinearMap o Y).IsHermitian := by
  intro Φ
  rw [entropyFlowRegionalStep_actual_pairs hQ p hp t ht]
  let H := entropyHermitianKrausList (entropyGibbsFourthUnit Q hQ) (entropyCanonicalKraus Φ.toLinearMap)
  let m := entropyFlowSourcePartner hQ o
  let C (i : (n×n)×Bool) := entropyTransportPartner m (H i)
  change (∑ i,(H i*Y*C i-C i*Y*H i)).IsHermitian
  change (∑ i,(H i*Y*C i-C i*Y*H i))ᴴ=_
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hH : (H i).IsHermitian := entropyHermitianKrausList_isHermitian (entropyGibbsFourthUnit Q hQ)
    (entropyCanonicalKraus Φ.toLinearMap) i
  have hC : (C i)ᴴ=-(C i) := entropyTransportPartner_conjTranspose
    (entropyPartnerFilter_isHermitian hQ ho) hH
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hH.eq,hY.eq,hC,
    Matrix.neg_mul,Matrix.mul_neg,mul_assoc]
  abel

omit [Nonempty n] in
theorem entropyFlowRotation_preserves_hermitian {X Y : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (entropyFlowRotation hQ X*Y-Y*entropyFlowRotation hQ X).IsHermitian := by
  change (entropyFlowRotation hQ X*Y-Y*entropyFlowRotation hQ X)ᴴ=_
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hY.eq,
    entropyFlowRotation_skew hQ hX,Matrix.neg_mul,Matrix.mul_neg]
  abel

end TFIMCKG
