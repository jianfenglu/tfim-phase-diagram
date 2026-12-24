module
public import TFIMCKG.OrderedFKCoarseOccupancyMeshBound

/-! Finite physical mixed pair upper bound, including distinct tags
in one dyadic bin. Only the local rate factors enter. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E]

def orderedFKTaggedMeshCell {M : ℕ} (c : E⊕V) (i : Fin (M+1)) : GraphFKEdge V E M :=
  match c with
  | .inl e=>.inl (e,i)
  | .inr x=>.inr (x,i)

theorem orderedFKTaggedMeshCell_inj_tag {M : ℕ} {c c' : E⊕V} {i i' : Fin (M+1)}
    (h : orderedFKTaggedMeshCell c i=orderedFKTaggedMeshCell c' i') : c=c' := by
  have he := congrArg (Sum.map Prod.fst Prod.fst) h
  cases c <;> cases c' <;> exact he

theorem orderedFKTaggedMeshCell_inj_time {M : ℕ} {c c' : E⊕V} {i i' : Fin (M+1)}
    (h : orderedFKTaggedMeshCell c i=orderedFKTaggedMeshCell c' i') : i=i' := by
  have he := congrArg (Sum.elim Prod.snd Prod.snd) h
  cases c <;> cases c' <;> exact he

theorem orderedFKTaggedMeshCell_hasMark {M : ℕ} (w : GraphFKEdge V E M→Bool)
    (c : E⊕V) (i : Fin (M+1)) :
    orderedFKMeshHasMark w c i ↔
      w (orderedFKTaggedMeshCell c i)=orderedFKMeshMarkBit (orderedFKTaggedMeshCell c i) := by
  cases c <;> rfl

theorem orderedFKTaggedMeshCell_rate {M : ℕ} (J : E→ℝ) (g : ℝ)
    (c : E⊕V) (i : Fin (M+1)) :
    orderedFKMeshMarkRate J g (orderedFKTaggedMeshCell c i)=orderedFKMarkTagRate J g c := by
  cases c <;> rfl

theorem orderedFKMeshHasMark_pair_probability_le (M : ℕ) (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g) (c c' : E⊕V)
    (i i' : Fin (M+1)) (hc : c≠c' ∨ i≠i') :
    fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun w=>if orderedFKMeshHasMark w c i∧orderedFKMeshHasMark w c' i' then (1:ℝ) else 0)≤
      (orderedFKMarkTagRate J g c / ((M:ℝ)+1))*(orderedFKMarkTagRate J g c' / ((M:ℝ)+1)) := by
  let u := orderedFKTaggedMeshCell c i
  let v := orderedFKTaggedMeshCell c' i'
  have huv : u≠v := by
    intro h
    rcases hc with hn|hn
    · exact hn (orderedFKTaggedMeshCell_inj_tag h)
    · exact hn (orderedFKTaggedMeshCell_inj_time h)
  have hp := orderedFKMesh_prescribedMarks_probability_le M s d J hJ g hg {u,v}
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

def orderedFKDyadicMeshWindowCells (M : ℕ) (z : OrderedFKDyadicIndex (E⊕V)) :
    Finset (Fin (M+1)) :=
  orderedFKTimeCutCells M ((z.2.2:ℝ)/(2:ℝ)^z.2.1) (((z.2.2:ℝ)+1)/(2:ℝ)^z.2.1)

theorem orderedFKDyadicMeshWindowCells_card (M : ℕ) (z : OrderedFKDyadicIndex (E⊕V)) :
    ((orderedFKDyadicMeshWindowCells M z).card:ℝ)≤
      ((M:ℝ)+1)*((2:ℝ)^z.2.1)⁻¹+1 := by
  let a := (z.2.2:ℝ)/(2:ℝ)^z.2.1
  let b := ((z.2.2:ℝ)+1)/(2:ℝ)^z.2.1
  have h := orderedFKTimeCutCells_card_le M a b
    (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have he : b-a=((2:ℝ)^z.2.1)⁻¹ := by
    unfold a b
    field_simp <;> ring
  rw [he] at h
  exact h

theorem orderedFKDyadicMeshWindowCells_hasMark_iff (M : ℕ) (z : OrderedFKDyadicIndex (E⊕V))
    (w : GraphFKEdge V E M→Bool) :
    orderedFKMeshDyadicOccupies M w z ↔
      ∃ i∈orderedFKDyadicMeshWindowCells M z,orderedFKMeshHasMark w z.1 i := by
  unfold orderedFKDyadicMeshWindowCells orderedFKTimeCutCells orderedFKMeshDyadicOccupies
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,h₁,h₂,hm⟩; exact ⟨j,⟨h₁,h₂⟩,hm⟩
  · rintro ⟨j,⟨h₁,h₂⟩,hm⟩; exact ⟨j,h₁,h₂,hm⟩

def orderedFKDyadicCutsApart {Γ : Type} (z z' : OrderedFKDyadicIndex Γ) : Prop :=
  (((z.2.2:ℝ)+1)/(2:ℝ)^z.2.1 ≤ (z'.2.2:ℝ)/(2:ℝ)^z'.2.1) ∨
  (((z'.2.2:ℝ)+1)/(2:ℝ)^z'.2.1 ≤ (z.2.2:ℝ)/(2:ℝ)^z.2.1)

theorem orderedFKDyadicMeshWindowCells_disjoint (M : ℕ)
    (z z' : OrderedFKDyadicIndex (E⊕V)) (h : orderedFKDyadicCutsApart z z') :
    Disjoint (orderedFKDyadicMeshWindowCells M z) (orderedFKDyadicMeshWindowCells M z') := by
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  unfold orderedFKDyadicMeshWindowCells orderedFKTimeCutCells at hi hi'
  have hk := (Finset.mem_filter.mp hi).2
  have hk' := (Finset.mem_filter.mp hi').2
  have mono : Monotone (fkTimeBin (M+1)) := fun _ _ hab=>
    Int.floor_mono (mul_le_mul_of_nonneg_left hab (by positivity))
  rcases h with h|h
  · exact (not_lt_of_ge ((mono h).trans hk'.1)) hk.2
  · exact (not_lt_of_ge ((mono h).trans hk.1)) hk'.2

def orderedFKDyadicMeshRateBound (M : ℕ) (J : E→ℝ) (g : ℝ) (z : OrderedFKDyadicIndex (E⊕V)) : ℝ :=
  orderedFKMarkTagRate J g z.1 * (((2:ℝ)^z.2.1)⁻¹ + ((M:ℝ)+1)⁻¹)

theorem orderedFKMeshDyadicOccupies_pair_probability_le (M : ℕ) (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (z z' : OrderedFKDyadicIndex (E⊕V)) (hd : z.1≠z'.1 ∨ orderedFKDyadicCutsApart z z') :
    fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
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
      _ = _ := by unfold orderedFKDyadicMeshRateBound; field_simp <;> ring
  calc
    _ ≤ ∑ ij∈U,fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun w=>if f ij w then (1:ℝ) else 0) := by
      have h := orderedFKFreeAverage_exists_le_sum (graphFKSrc s) (graphFKDst d)
        (graphFKCoupling M J g) (graphFKCoupling_nonneg M J g hg hJ) U f
      convert h using 2
      · funext w
        by_cases hW : ∃ ij∈U,f ij w <;> simp [hreg,hW]
      · rename_i ij hij
        apply congrArg (fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g))
        funext w
        by_cases hW : f ij w <;> simp [hW]
    _ ≤ ∑ _ij∈U,r*r' :=
      Finset.sum_le_sum (fun ij hij=>by
        apply orderedFKMeshHasMark_pair_probability_le M s d J hJ g hg z.1 z'.1 ij.1 ij.2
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

end TFIMCKG
