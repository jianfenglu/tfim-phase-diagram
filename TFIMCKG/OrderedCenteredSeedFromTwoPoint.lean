module
public import TFIMCKG.OrderedPeriodicNativeExponential
public import TFIMCKG.CriticalSeamCorrelation
public import TFIMCKG.CriticalPeriodicExit
public import TFIMCKG.OrderedDyadicFirstHit

/-! The centered short-arm seed follows from a physical free-square
two-point lower bound, without constructing a continuum arm event.
The exact first-hit truncation is on the original discrete FK graph. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Matrix Interval

section FirstHit
variable {V E : Type*} [Fintype V] [Fintype E]

theorem orderedFK_centeredShortMissing_le_one_sub_connection
    (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e)
    (rad : V→ℕ) (hNear : ∀ e,rad (s e)≤rad (d e)+1 ∧ rad (d e)≤rad (s e)+1)
    (x y : V) (r : ℕ) (hx : rad x<r) (hy : r≤rad y) :
    fkFreeAverage s d J (orderedFKShortArmMissing s d rad x r)≤
      1-fkFreeAverage s d J (fun a=>if fkIntrinsicConnected s d a x y then 1 else 0) := by
  let Z := fkFreePartition s d J
  let W := fkFreeBondMarginal s d J
  let F := orderedFKShortArmMissing s d rad x r
  let H (a : E→Bool) : ℝ := if fkIntrinsicConnected s d a x y then 1 else 0
  have hZ : 0<Z := fkFreePartition_pos s d J hJ
  have hPair (a : E→Bool) : F a≤1-H a := by
    by_cases ha : fkIntrinsicConnected s d a x y
    · obtain ⟨z,hz,hPath,_⟩ := orderedFK_firstHit_closed_ball s d rad hNear a r hx hy ha
      have hArm : orderedFKRadialArm s d rad a x r := ⟨z,hz,hPath⟩
      simp [F,H,ha,orderedFKShortArmMissing,hArm]
    · unfold F H orderedFKShortArmMissing
      simp only [ha,ite_false,sub_zero]
      split <;> norm_num
  have hAlgebra : 1-(∑ a,W a*H a)/Z=(Z-∑ a,W a*H a)/Z := by
    field_simp [hZ.ne'] <;> ring
  change (∑ a,W a*F a)/Z ≤ 1-(∑ a,W a*H a)/Z
  rw [hAlgebra]
  apply div_le_div_of_nonneg_right _ hZ.le
  unfold Z fkFreePartition
  change (∑ a,W a*F a)≤(∑ a,W a)-(∑ a,W a*H a)
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro a _
  have hW : 0≤W a := fkFreeBondMarginal_nonneg s d J hJ a
  calc
    _ ≤ W a*(1-H a) := mul_le_mul_of_nonneg_left (hPair a) hW
    _ = _ := by ring

end FirstHit

def orderedCenteredAxialTarget (R r : ℕ) (hr : r≤R) : Site (2*R+1) :=
  (⟨R+r,by omega⟩,⟨R,by omega⟩)

theorem orderedCenteredAxialTarget_radius (R M r : ℕ) (hr : r≤R) :
    orderedTrotterSupMetric .free (criticalBoxCenter R,(0:Fin (M+1)))
      (orderedCenteredAxialTarget R r hr,(0:Fin (M+1)))=r := by
  change max (Nat.dist R (R+r)) (Nat.dist R R)=r
  unfold Nat.dist
  simp <;> omega

def OrderedCenteredBornTwoPointSupplier (K g m : ℝ) : Prop :=
  ∀ r≥1,∃ R,∃ hr : r≤R,
    3*m/4<criticalBornCorrelation (2*R+1) .free K g (criticalBoxCenter R)
      (orderedCenteredAxialTarget R r hr)

theorem orderedCenteredFreeSeed_of_born_twoPoint
    (K g m : ℝ) (hK : 0≤K) (hg : 0<g)
    (hTwo : OrderedCenteredBornTwoPointSupplier K g m) :
    OrderedCenteredFreeSeedSupplier K g m := by
  intro r hr
  obtain ⟨R,hR,hcorr⟩ := hTwo r hr
  refine ⟨R,hR,?_⟩
  let L := 2*R+1
  let x := criticalBoxCenter R
  let y := orderedCenteredAxialTarget R r hR
  have hLim := fkTrotterSameTimeConnection_tendsto L .free K g hg x y
  have hc : ∀ᶠ M : ℕ in atTop,3*m/4<
      fkFreeAverage (@fkTrotterSrc L M .free) fkTrotterDst (fkTrotterCoupling K g)
        (fun a=>if fkIntrinsicConnected fkTrotterSrc fkTrotterDst a (x,0) (y,0) then 1 else 0) :=
    (tendsto_order.mp hLim).1 _ hcorr
  filter_upwards [hc] with M hM
  let rad := orderedTrotterSupMetric .free (x,(0 : Fin (M+1)))
  have hz : rad (x,0)<r := by
    change orderedTrotterSupMetric .free (x,(0 : Fin (M+1))) (x,0)<r
    rw [orderedTrotterSupMetric_zero]
    omega
  have ht : r≤rad (y,0) := (orderedCenteredAxialTarget_radius R M r hR).ge
  have hm := orderedFK_centeredShortMissing_le_one_sub_connection (@fkTrotterSrc L M .free)
    fkTrotterDst (fkTrotterCoupling K g) (fkTrotterCoupling_nonneg hK hg)
    rad (orderedTrotterSupMetric_near .free (x,0)) (x,0) (y,0) r hz ht
  exact hm.trans (sub_le_sub_left hM.le _)

theorem tfim_CKG_periodic_exponential_of_centered_born_twoPoint
    (K g u m : ℝ) (rStatic : ℕ) (hu : 0≤u) (huK : u<K) (hg : 0<g)
    (hm : 0<m) (hm₁ : 3*m/4≤1)
    (hmag : ∀ n k : ℕ,∀ x∈Set.Icc u K,∀ y (i : ℕ),i≤k+1 →
      m<rectPinMean n k x g (rectPinColumn n k y i))
    (hI : (∫ t in (0:ℝ)..K,orderedCanonicalLineResponse rStatic K g t)≤(2*m^2*(K-u))/8)
    (hTwo : OrderedCenteredBornTwoPointSupplier K g m) :
    OrderedGaussianExponentialSlowdown .periodic K g :=
  tfim_CKG_periodic_exponential_of_centered_free_seed K g u m rStatic hu huK hg hm hm₁ hmag hI
    (orderedCenteredFreeSeed_of_born_twoPoint K g m (hu.trans huK.le) hg hTwo)

end TFIMCKG
