module
public import TFIMCKG.OrderedIncreasingAssociationLimit
public import TFIMCKG.OrderedFKAmbientFiniteTestMonotone
public import TFIMCKG.FiniteFKAssociation

/-! FKG for arbitrary increasing finite observed words of the same
actual free thermodynamic FK code. This uses the normalized finite
Trotter FKG, then the fixed-volume mark limit, then box exhaustion. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology BigOperators

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

theorem orderedFKFreeAverage_product_le {V E : Type} [Fintype V] [Fintype E]
    (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e) (F G : (E→Bool)→ℝ)
    (hF : ∀ b,0≤F b) (hG : ∀ b,0≤G b) (hFM : Monotone F) (hGM : Monotone G) :
    fkFreeAverage s d J F * fkFreeAverage s d J G ≤ fkFreeAverage s d J (fun b=>F b*G b) := by
  let Z := fkFreePartition s d J
  have hZ : 0<Z := fkFreePartition_pos s d J hJ
  unfold fkFreeAverage
  change (_ / Z) * (_ / Z) ≤ _ / Z
  rw [←mul_div_mul_comm,div_le_iff₀ (mul_pos hZ hZ)]
  rw [show (∑ a,fkFreeBondMarginal s d J a * (F a*G a))/Z*(Z*Z) =
    Z*(∑ a,fkFreeBondMarginal s d J a * (F a*G a)) by field_simp]
  exact fkFreeBondMarginal_fkg s d J hJ F G hF hG hFM hGM

theorem orderedFKDyadicTestMesh_mono {V E I : Type} [Fintype V] [Fintype E] (M : ℕ)
    (q : I→OrderedFKDyadicIndex (E⊕V)) (F : (I→Bool)→ℝ) (hF : Monotone F) :
    Monotone (@orderedFKDyadicTestMesh V E I M q F) := by
  intro a b hab
  apply hF
  intro i
  change orderedFKMeshDyadicCode M a (q i)≤orderedFKMeshDyadicCode M b (q i)
  cases h : orderedFKMeshDyadicCode M a (q i)
  · simp
  · rw [orderedFKMeshDyadicCode_true_mono hab (q i) h]

theorem orderedFKAmbientDyadicFiniteTest_integral_association
    {I : Type} [Fintype I]
    (R : ℕ) (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g)
    (q : I→OrderedFKDyadicIndex OrderedFKAmbientTag)
    (z : I→OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))
    (hz : ∀ i,orderedFKCenteredTag R (z i)=(q i).1)
    (F G : (I→Bool)→ℝ) (hF : ∀ a,F a∈Icc (0:ℝ) 1) (hG : ∀ a,G a∈Icc (0:ℝ) 1)
    (hFM : Monotone F) (hGM : Monotone G) :
    (∫ C,F (fun i=>C (q i)) ∂orderedFKAmbientFreeDyadicLaw R K hK g hg) *
      (∫ C,G (fun i=>C (q i)) ∂orderedFKAmbientFreeDyadicLaw R K hK g hg) ≤
      ∫ C,F (fun i=>C (q i))*G (fun i=>C (q i)) ∂orderedFKAmbientFreeDyadicLaw R K hK g hg := by
  let f i := (z i,(q i).2)
  let s := @orderedRectBondSrc (2*R) (2*R)
  let d := @orderedRectBondDst (2*R) (2*R)
  let J (e : OrderedRectBond (2*R) (2*R)) := K
  have hJ (e : OrderedRectBond (2*R) (2*R)) : 0≤J e := hK
  have hAbs (H : (I→Bool)→ℝ) (hH : ∀ a,H a∈Icc (0:ℝ) 1) (a : I→Bool) : |H a|≤1 := by
    rw [abs_of_nonneg (hH a).1]
    exact (hH a).2
  have hProd (a : I→Bool) : (F a*G a)∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hF a).1 (hG a).1,mul_le_one₀ (hF a).2 (hG a).1 (hG a).2⟩
  have L (H : (I→Bool)→ℝ) (hH : ∀ a,H a∈Icc (0:ℝ) 1) :=
    orderedFKDyadicTestPhysical_tendsto s d J hJ g hg f H (hAbs H hH)
  rw [orderedFKAmbientDyadicFiniteTest_integral_read R K hK g hg q F z hz,
    orderedFKAmbientDyadicFiniteTest_integral_read R K hK g hg q G z hz,
    orderedFKAmbientDyadicFiniteTest_integral_read R K hK g hg q (fun a=>F a*G a) z hz]
  apply le_of_tendsto_of_tendsto' ((L F hF).mul (L G hG)) (L _ hProd)
  intro M
  exact orderedFKFreeAverage_product_le (graphFKSrc s) (graphFKDst d)
    (graphFKCoupling M J g) (graphFKCoupling_nonneg M J g hg hJ)
    (orderedFKDyadicTestMesh f F) (orderedFKDyadicTestMesh f G)
    (fun a=>(hF _).1) (fun a=>(hG _).1)
    (orderedFKDyadicTestMesh_mono M f F hFM) (orderedFKDyadicTestMesh_mono M f G hGM)

theorem orderedFKAmbientFree_cylinder_association
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (A B : Set OrderedFKAmbientDyadicCode) (hA : OrderedIncreasingCylinder A)
    (hB : OrderedIncreasingCylinder B) :
    OrderedEventAssociation (μ:Measure OrderedFKAmbientDyadicCode) A B := by
  obtain ⟨S,C,D,hC,hD,rfl,rfl⟩ := orderedIncreasingCylinder_commonSupport hA hB
  let q : S→OrderedFKDyadicIndex OrderedFKAmbientTag := fun i=>i.val
  let F (a : S→Bool) := if a∈C then (1:ℝ) else 0
  let G (a : S→Bool) := if a∈D then (1:ℝ) else 0
  have hFM : Monotone F := by
    intro a b h
    by_cases ha : a∈C
    · simp [F,ha,hC h ha]
    · by_cases hb : b∈C <;> simp [F,ha,hb]
  have hGM : Monotone G := by
    intro a b h
    by_cases ha : a∈D
    · simp [G,ha,hD h ha]
    · by_cases hb : b∈D <;> simp [G,ha,hb]
  have hF (a : S→Bool) : F a∈Icc (0:ℝ) 1 := by
    by_cases h : a∈C <;> simp [F,h]
  have hG (a : S→Bool) : G a∈Icc (0:ℝ) 1 := by
    by_cases h : a∈D <;> simp [G,h]
  have hFit : ∀ᶠ R in atTop,∀ i : S,∃ z,orderedFKCenteredTag R z=(q i).1 :=
    eventually_all.mpr fun i=>orderedFKAmbientTag_eventually_fits (q i).1
  have hMeas : Measurable (S.restrict : OrderedFKAmbientDyadicCode→(S→Bool)) :=
    Measurable.of_eval (fun i=>measurable_pi_apply i.val)
  have hc : MeasurableSet (S.restrict ⁻¹' C) := hMeas (Set.toFinite C).measurableSet
  have hd : MeasurableSet (S.restrict ⁻¹' D) := hMeas (Set.toFinite D).measurableSet
  have hIndC : (fun X : OrderedFKAmbientDyadicCode=>F (S.restrict X)) =
      (S.restrict ⁻¹' C).indicator 1 := by
    funext X
    simp [F,Set.indicator]
  have hIndD : (fun X : OrderedFKAmbientDyadicCode=>G (S.restrict X)) =
      (S.restrict ⁻¹' D).indicator 1 := by
    funext X
    simp [G,Set.indicator]
  have hIndCD : (fun X : OrderedFKAmbientDyadicCode=>F (S.restrict X)*G (S.restrict X)) =
      ((S.restrict ⁻¹' C)∩(S.restrict ⁻¹' D)).indicator 1 := by
    funext X
    by_cases hx : S.restrict X∈C <;> by_cases hy : S.restrict X∈D <;> simp [F,G,Set.indicator,hx,hy]
  unfold OrderedEventAssociation
  rw [←integral_indicator_one hc,←integral_indicator_one hd,←integral_indicator_one (hc.inter hd),
    ←hIndC,←hIndD,←hIndCD]
  apply le_of_tendsto_of_tendsto ((hμ S F).mul (hμ S G)) (hμ S (fun a=>F a*G a))
  filter_upwards [hFit] with R hz
  exact orderedFKAmbientDyadicFiniteTest_integral_association R K hK g hg q
    (fun i=>Classical.choose (hz i)) (fun i=>Classical.choose_spec (hz i)) F G hF hG hFM hGM

end TFIMCKG
