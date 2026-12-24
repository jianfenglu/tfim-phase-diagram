module
public import TFIMCKG.OrderedFKWiredMeshMarkBounds
public import TFIMCKG.OrderedFKCoarseOccupancyPairCircle

/-! True wired continuum dyadic one- and two-mark occupation bounds,
deduced on the exact physical mesh before taking its stable finite
Poisson limit. No independence between bins is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
set_option linter.style.haveILetI false
open Filter MeasureTheory
open scoped Classical Topology BigOperators NNReal

variable {V E : Type} [Fintype V] [Fintype E]

theorem orderedFKWiredMesh_exists_le_sum {I : Type} (M : ℕ) (s d : E→V)
    (P : Set V) (hP : P.Nonempty)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (D : Finset I) (A : I→(GraphFKEdge V E M→Bool)→Prop) :
    meshCountTiltedMean M (graphMeshTrotterOpen M J g) (graphMeshUnpinnedClusters M s d P)
      (fun w=>@ite ℝ (∃ i∈D,A i w) (Classical.propDecidable _) 1 0)≤
      ∑ i∈D,meshCountTiltedMean M (graphMeshTrotterOpen M J g) (graphMeshUnpinnedClusters M s d P)
        (fun w=>if A i w then 1 else 0) := by
  simp_rw [orderedFKWiredMesh_countTilt_eq_quotientFree M s d P hP]
  letI : Fintype (OrderedWireQuotientVertex (Prod.fst ⁻¹' P : Set (GraphFKVertex V M))) := Fintype.ofFinite _
  exact orderedFKFreeAverage_exists_le_sum _ _ _ (graphFKCoupling_nonneg M J g hg hJ) D A

theorem orderedFKWiredMeshHasMark_probability_le (M : ℕ) (s d : E→V) (P : Set V) (hP : P.Nonempty)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g) (c : E⊕V) (i : Fin (M+1)) :
    meshCountTiltedMean M (graphMeshTrotterOpen M J g) (graphMeshUnpinnedClusters M s d P)
      (fun w=>if orderedFKMeshHasMark w c i then (1:ℝ) else 0)≤
        orderedFKMarkTagRate J g c / ((M:ℝ)+1) := by
  cases c with
  | inl e =>
    have H := orderedFKWiredMesh_prescribedMarks_probability_le M s d P hP J hJ g hg {.inl (e,i)}
    rw [Finset.prod_singleton] at H
    convert H using 2
    · funext w
      by_cases he : w (.inl (e,i))=true <;>
        simp [orderedFKMeshHasMark,orderedFKPrescribedMarks,orderedFKMeshMarkBit,he]
    · rfl
  | inr x =>
    have H := orderedFKWiredMesh_prescribedMarks_probability_le M s d P hP J hJ g hg {.inr (x,i)}
    rw [Finset.prod_singleton] at H
    convert H using 2
    · funext w
      by_cases he : w (.inr (x,i))=false <;>
        simp [orderedFKMeshHasMark,orderedFKPrescribedMarks,orderedFKMeshMarkBit,he]
    · rfl

theorem orderedFKWiredMeshDyadicOccupies_probability_le (M : ℕ) (s d : E→V) (P : Set V) (hP : P.Nonempty)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (z : OrderedFKDyadicIndex (E⊕V)) :
    meshCountTiltedMean M (graphMeshTrotterOpen M J g) (graphMeshUnpinnedClusters M s d P)
      (fun w=>if orderedFKMeshDyadicOccupies M w z then (1:ℝ) else 0)≤
        orderedFKMarkTagRate J g z.1 * ((2:ℝ)^z.2.1)⁻¹ +
          orderedFKMarkTagRate J g z.1 / ((M:ℝ)+1) := by
  let a := (z.2.2:ℝ)/(2:ℝ)^z.2.1
  let b := ((z.2.2:ℝ)+1)/(2:ℝ)^z.2.1
  let D := orderedFKTimeCutCells M a b
  have hReg (w : GraphFKEdge V E M→Bool) :
      orderedFKMeshDyadicOccupies M w z ↔ ∃ i∈D,orderedFKMeshHasMark w z.1 i := by
    unfold D orderedFKTimeCutCells orderedFKMeshDyadicOccupies
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,a,b]
    constructor
    · rintro ⟨j,hl,hu,hm⟩; exact ⟨j,⟨hl,hu⟩,hm⟩
    · rintro ⟨j,⟨hl,hu⟩,hm⟩; exact ⟨j,hl,hu,hm⟩
  have h := orderedFKWiredMesh_exists_le_sum M s d P hP J hJ g hg D
    (fun i w=>orderedFKMeshHasMark w z.1 i)
  have hCount := orderedFKTimeCutCells_card_le M a b
    (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hΔ : b-a=((2:ℝ)^z.2.1)⁻¹ := by
    unfold a b
    field_simp; ring
  rw [hΔ] at hCount
  have hRate := orderedFKMarkTagRate_nonneg J hJ g hg.le z.1
  calc
    _ ≤ ∑ i∈D,meshCountTiltedMean M (graphMeshTrotterOpen M J g) (graphMeshUnpinnedClusters M s d P)
          (fun w=>if orderedFKMeshHasMark w z.1 i then (1:ℝ) else 0) := by
      convert h using 2
      funext w
      by_cases hW : ∃ i∈D,orderedFKMeshHasMark w z.1 i <;> simp [hReg,hW]
    _ ≤ ∑ _i∈D,orderedFKMarkTagRate J g z.1 / ((M:ℝ)+1) :=
      Finset.sum_le_sum fun i _=>orderedFKWiredMeshHasMark_probability_le M s d P hP J hJ g hg z.1 i
    _ = (D.card:ℝ)*(orderedFKMarkTagRate J g z.1 / ((M:ℝ)+1)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (((M:ℝ)+1)*((2:ℝ)^z.2.1)⁻¹+1)*(orderedFKMarkTagRate J g z.1 / ((M:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right hCount (div_nonneg hRate (by positivity))
    _ = _ := by field_simp

theorem orderedFKWiredMeshHasMark_pair_probability_le (M : ℕ) (s d : E→V) (P : Set V) (hP : P.Nonempty)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g) (c c' : E⊕V)
    (i i' : Fin (M+1)) (hc : c≠c' ∨ i≠i') :
    meshCountTiltedMean M (graphMeshTrotterOpen M J g) (graphMeshUnpinnedClusters M s d P)
      (fun w=>if orderedFKMeshHasMark w c i∧orderedFKMeshHasMark w c' i' then (1:ℝ) else 0)≤
      (orderedFKMarkTagRate J g c / ((M:ℝ)+1))*(orderedFKMarkTagRate J g c' / ((M:ℝ)+1)) := by
  let u := orderedFKTaggedMeshCell c i
  let v := orderedFKTaggedMeshCell c' i'
  have huv : u≠v := by
    intro h
    rcases hc with hn|hn
    · exact hn (orderedFKTaggedMeshCell_inj_tag h)
    · exact hn (orderedFKTaggedMeshCell_inj_time h)
  have hp := orderedFKWiredMesh_prescribedMarks_probability_le M s d P hP J hJ g hg {u,v}
  rw [Finset.prod_insert (by simpa using huv),Finset.prod_singleton] at hp
  have he (w : GraphFKEdge V E M→Bool) : orderedFKPrescribedMarks {u,v} orderedFKMeshMarkBit w ↔
      orderedFKMeshHasMark w c i∧orderedFKMeshHasMark w c' i' := by
    constructor
    · intro h
      exact ⟨(orderedFKTaggedMeshCell_hasMark w c i).mpr (h u (Finset.mem_insert_self _ _)),
        (orderedFKTaggedMeshCell_hasMark w c' i').mpr
          (h v (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
    · rintro ⟨h,h'⟩ e he
      simp only [Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact (orderedFKTaggedMeshCell_hasMark w c i).mp h
      · exact (orderedFKTaggedMeshCell_hasMark w c' i').mp h'
  simp only [u,v,orderedFKTaggedMeshCell_rate] at hp
  convert hp using 2
  funext w
  by_cases h : orderedFKMeshHasMark w c i∧orderedFKMeshHasMark w c' i' <;>
    simp [he,h,u,v]

theorem orderedFKWiredMeshDyadicOccupies_pair_probability_le (M : ℕ) (s d : E→V) (P : Set V) (hP : P.Nonempty)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (z z' : OrderedFKDyadicIndex (E⊕V)) (hd : z.1≠z'.1 ∨ orderedFKDyadicCutsApart z z') :
    meshCountTiltedMean M (graphMeshTrotterOpen M J g) (graphMeshUnpinnedClusters M s d P)
      (fun w=>if orderedFKMeshDyadicOccupies M w z∧orderedFKMeshDyadicOccupies M w z' then (1:ℝ) else 0)≤
        orderedFKDyadicMeshRateBound M J g z * orderedFKDyadicMeshRateBound M J g z' := by
  let D := orderedFKDyadicMeshWindowCells M z
  let D' := orderedFKDyadicMeshWindowCells M z'
  let U := D ×ˢ D'
  let f (ij : Fin (M+1)×Fin (M+1)) (w : GraphFKEdge V E M→Bool) :=
    orderedFKMeshHasMark w z.1 ij.1 ∧ orderedFKMeshHasMark w z'.1 ij.2
  have hreg (w : GraphFKEdge V E M→Bool) :
      orderedFKMeshDyadicOccupies M w z∧orderedFKMeshDyadicOccupies M w z' ↔ ∃ ij∈U,f ij w := by
    rw [orderedFKDyadicMeshWindowCells_hasMark_iff,orderedFKDyadicMeshWindowCells_hasMark_iff]
    constructor
    · rintro ⟨⟨i,hi,hm⟩,⟨j,hj,hm'⟩⟩
      exact ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,hm,hm'⟩
    · rintro ⟨⟨i,j⟩,hM,hm,hm'⟩
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hM
      exact ⟨⟨i,hi,hm⟩,⟨j,hj,hm'⟩⟩
  let r := orderedFKMarkTagRate J g z.1 / ((M:ℝ)+1)
  let r' := orderedFKMarkTagRate J g z'.1 / ((M:ℝ)+1)
  have hR : 0≤r := div_nonneg (orderedFKMarkTagRate_nonneg J hJ g hg.le _) (by positivity)
  have hR' : 0≤r' := div_nonneg (orderedFKMarkTagRate_nonneg J hJ g hg.le _) (by positivity)
  have hN (a : OrderedFKDyadicIndex (E⊕V)) :
      ((orderedFKDyadicMeshWindowCells M a).card:ℝ) * (orderedFKMarkTagRate J g a.1 / ((M:ℝ)+1))≤
        orderedFKDyadicMeshRateBound M J g a := by
    calc
      _ ≤ (((M:ℝ)+1)*((2:ℝ)^a.2.1)⁻¹+1)*(orderedFKMarkTagRate J g a.1 / ((M:ℝ)+1)) :=
        mul_le_mul_of_nonneg_right (orderedFKDyadicMeshWindowCells_card M a)
          (div_nonneg (orderedFKMarkTagRate_nonneg J hJ g hg.le _) (by positivity))
      _ = _ := by unfold orderedFKDyadicMeshRateBound; field_simp
  calc
    _ ≤ ∑ ij∈U,meshCountTiltedMean M (graphMeshTrotterOpen M J g) (graphMeshUnpinnedClusters M s d P)
      (fun w=>if f ij w then (1:ℝ) else 0) := by
      have h := orderedFKWiredMesh_exists_le_sum M s d P hP J hJ g hg U f
      convert h using 2
      · funext w
        by_cases hW : ∃ ij∈U,f ij w <;> simp [hreg,hW]
      · rename_i ij hij
        apply congrArg (meshCountTiltedMean M (graphMeshTrotterOpen M J g) (graphMeshUnpinnedClusters M s d P))
        funext w
        by_cases hW : f ij w <;> simp [hW]
    _ ≤ ∑ _ij∈U,r*r' :=
      Finset.sum_le_sum (fun ij hij=>by
        apply orderedFKWiredMeshHasMark_pair_probability_le M s d P hP J hJ g hg z.1 z'.1 ij.1 ij.2
        rcases hd with h|h
        · exact .inl h
        · apply Or.inr
          obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
          intro he
          exact Finset.disjoint_left.mp (orderedFKDyadicMeshWindowCells_disjoint M z z' h) hi (he.symm ▸ hj))
    _ = ((D.card:ℝ)*r)*((D'.card:ℝ)*r') := by
      unfold U
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul (hN z) (hN z') (mul_nonneg (by positivity) hR')
      ((mul_nonneg (by positivity) hR).trans (hN z))

variable [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)] [Nonempty V]

theorem orderedFKWiredDyadicPhysical_occupancy_tendsto (s d : E→V) (P : Set V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (z : OrderedFKDyadicIndex (E⊕V)) :
    Tendsto (fun M : ℕ=>meshCountTiltedMean M (graphMeshTrotterOpen M J g) (graphMeshUnpinnedClusters M s d P)
      (fun w=>if orderedFKMeshDyadicOccupies M w z then (1:ℝ) else 0)) atTop
      (𝓝 (∫w,(if orderedFKMarkOccupies id w z then (1:ℝ) else 0)
        ∂orderedPhysicalFKWiredMarkLaw s d P J hJ g hg)) := by
  let S : Finset (OrderedFKDyadicIndex (E⊕V)) := {z}
  let i : S := ⟨z,by simp [S]⟩
  let F (q : S→Bool) := orderedFKDyadicOccupancyTest (orderedFKTagIsDeath z.1) (q i)
  have hF (q : S→Bool) : |F q|≤1 := by
    unfold F orderedFKDyadicOccupancyTest
    split <;> norm_num
  have h := orderedFKWiredDyadicPhysical_cylinder_tendsto s d P J hJ g hg S F hF
  have hM (M : ℕ) (w : GraphFKEdge V E M→Bool) :
      F (fun j=>orderedFKMeshDyadicCode M w j.val)=
      if orderedFKMeshDyadicOccupies M w z then 1 else 0 :=
    orderedFKDyadicOccupancyTest_mesh M w z
  have hC (w : PoissonIIDMarks ((E⊕V)×ℝ)) : F (fun j=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w j.val)=
      if orderedFKMarkOccupies id w z then 1 else 0 :=
    orderedFKDyadicOccupancyTest_circle z w
  simp_rw [hM,hC] at h
  exact h

theorem orderedPhysicalFKWiredDyadic_occupancy_probability_le (s d : E→V) (P : Set V) (hP : P.Nonempty)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (z : OrderedFKDyadicIndex (E⊕V)) :
    (orderedPhysicalFKWiredMarkLaw s d P J hJ g hg).real {w|orderedFKMarkOccupies id w z}≤
      orderedFKMarkTagRate J g z.1 * ((2:ℝ)^z.2.1)⁻¹ := by
  have hA := orderedFKMarkOccupies_measurable id measurable_id z
  rw [←integral_indicator_one hA]
  have hE : {w|orderedFKMarkOccupies id w z}.indicator (1 : PoissonIIDMarks ((E⊕V)×ℝ)→ℝ)=
      fun w=>if orderedFKMarkOccupies id w z then 1 else 0 := by
    funext w
    simp [Set.indicator]
  rw [hE]
  have h0 : Tendsto (fun m : ℕ=>orderedFKMarkTagRate J g z.1 / ((m:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (orderedFKMarkTagRate J g z.1)
  have hlim : Tendsto (fun m : ℕ=>orderedFKMarkTagRate J g z.1*((2:ℝ)^z.2.1)⁻¹+
      orderedFKMarkTagRate J g z.1 / ((m:ℝ)+1)) atTop
      (𝓝 (orderedFKMarkTagRate J g z.1*((2:ℝ)^z.2.1)⁻¹)) := by
    simpa using tendsto_const_nhds.add h0
  exact le_of_tendsto_of_tendsto' (orderedFKWiredDyadicPhysical_occupancy_tendsto s d P J hJ g hg z) hlim
    (fun M=>orderedFKWiredMeshDyadicOccupies_probability_le M s d P hP J hJ g hg z)

theorem orderedFKWiredDyadicPhysical_occupancy_pair_tendsto (s d : E→V) (P : Set V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (z z' : OrderedFKDyadicIndex (E⊕V)) :
    Tendsto (fun M : ℕ=>meshCountTiltedMean M (graphMeshTrotterOpen M J g) (graphMeshUnpinnedClusters M s d P)
      (fun w=>if orderedFKMeshDyadicOccupies M w z∧orderedFKMeshDyadicOccupies M w z' then (1:ℝ) else 0)) atTop
      (𝓝 (∫w,(if orderedFKMarkOccupies id w z∧orderedFKMarkOccupies id w z' then (1:ℝ) else 0)
        ∂orderedPhysicalFKWiredMarkLaw s d P J hJ g hg)) := by
  let S : Finset (OrderedFKDyadicIndex (E⊕V)) := {z,z'}
  let i : S := ⟨z,by simp [S]⟩
  let j : S := ⟨z',by simp [S]⟩
  let F (q : S→Bool) := orderedFKDyadicOccupancyTest (orderedFKTagIsDeath z.1) (q i) *
    orderedFKDyadicOccupancyTest (orderedFKTagIsDeath z'.1) (q j)
  have hF (q : S→Bool) : |F q|≤1 := by
    unfold F
    rw [abs_mul,←one_mul (1:ℝ)]
    exact mul_le_mul (orderedFKDyadicOccupancyTest_abs_le _ _)
      (orderedFKDyadicOccupancyTest_abs_le _ _) (abs_nonneg _) (by norm_num)
  have h := orderedFKWiredDyadicPhysical_cylinder_tendsto s d P J hJ g hg S F hF
  have hM (M : ℕ) (w : GraphFKEdge V E M→Bool) :
      F (fun a=>orderedFKMeshDyadicCode M w a.val)=
      if orderedFKMeshDyadicOccupies M w z∧orderedFKMeshDyadicOccupies M w z' then 1 else 0 := by
    unfold F
    dsimp [i,j]
    rw [orderedFKDyadicOccupancyTest_mesh,orderedFKDyadicOccupancyTest_mesh]
    by_cases h₁ : orderedFKMeshDyadicOccupies M w z <;>
      by_cases h₂ : orderedFKMeshDyadicOccupies M w z' <;> simp [h₁,h₂]
  have hC (w : PoissonIIDMarks ((E⊕V)×ℝ)) :
      F (fun a=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w a.val)=
      if orderedFKMarkOccupies id w z∧orderedFKMarkOccupies id w z' then 1 else 0 := by
    unfold F
    dsimp [i,j]
    rw [orderedFKDyadicOccupancyTest_circle,orderedFKDyadicOccupancyTest_circle]
    by_cases h₁ : orderedFKMarkOccupies id w z <;>
      by_cases h₂ : orderedFKMarkOccupies id w z' <;> simp [h₁,h₂]
  simp_rw [hM,hC] at h
  exact h

theorem orderedPhysicalFKWiredDyadic_occupancy_pair_probability_le (s d : E→V) (P : Set V) (hP : P.Nonempty)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (z z' : OrderedFKDyadicIndex (E⊕V)) (hd : z.1≠z'.1 ∨ orderedFKDyadicCutsApart z z') :
    (orderedPhysicalFKWiredMarkLaw s d P J hJ g hg).real
      {w|orderedFKMarkOccupies id w z∧orderedFKMarkOccupies id w z'}≤
        (orderedFKMarkTagRate J g z.1*((2:ℝ)^z.2.1)⁻¹) *
          (orderedFKMarkTagRate J g z'.1*((2:ℝ)^z'.2.1)⁻¹) := by
  have hA : MeasurableSet {w : PoissonIIDMarks ((E⊕V)×ℝ) |
      orderedFKMarkOccupies id w z∧orderedFKMarkOccupies id w z'} :=
    (orderedFKMarkOccupies_measurable id measurable_id z).inter
      (orderedFKMarkOccupies_measurable id measurable_id z')
  rw [←integral_indicator_one hA]
  have he : {w : PoissonIIDMarks ((E⊕V)×ℝ) |
      orderedFKMarkOccupies id w z∧orderedFKMarkOccupies id w z'}.indicator
    (1 : PoissonIIDMarks ((E⊕V)×ℝ)→ℝ) =
      fun w=>if orderedFKMarkOccupies id w z∧orderedFKMarkOccupies id w z' then 1 else 0 := by
    funext w
    simp [Set.indicator]
  rw [he]
  have h0 (a : OrderedFKDyadicIndex (E⊕V)) :
      Tendsto (fun M=>orderedFKDyadicMeshRateBound M J g a) atTop
        (𝓝 (orderedFKMarkTagRate J g a.1*((2:ℝ)^a.2.1)⁻¹)) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
    have H := (tendsto_const_nhds (x:=((2:ℝ)^a.2.1)⁻¹)).add h
    simpa [orderedFKDyadicMeshRateBound,one_div] using H.const_mul (orderedFKMarkTagRate J g a.1)
  exact le_of_tendsto_of_tendsto' (orderedFKWiredDyadicPhysical_occupancy_pair_tendsto s d P J hJ g hg z z')
    ((h0 z).mul (h0 z')) (fun M=>orderedFKWiredMeshDyadicOccupies_pair_probability_le M s d P hP J hJ g hg z z' hd)

end TFIMCKG
