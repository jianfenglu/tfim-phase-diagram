module
public import TFIMCKG.OrderedFKDyadicMeshStability
public import TFIMCKG.OrderedFKMarkedMeshUpper
public import TFIMCKG.OrderedFKTemporalDefects

/-! Uniform upper bound for one actual physical marked tag in one
coarse time interval. The bound depends on the local rate only. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

def orderedFKTimeCutCells (M : ℕ) (a b : ℝ) : Finset (Fin (M+1)) :=
  Finset.univ.filter (fun t=>fkTimeBin (M+1) a≤(t.val:ℤ) ∧ (t.val:ℤ)<fkTimeBin (M+1) b)

theorem orderedFKTimeCutCells_card_le (M : ℕ) (a b : ℝ) (h : a≤b) :
    ((orderedFKTimeCutCells M a b).card:ℝ)≤((M:ℝ)+1)*(b-a)+1 := by
  let A := fkTimeBin (M+1) a
  let B := fkTimeBin (M+1) b
  let D := orderedFKTimeCutCells M a b
  have hab : A≤B := Int.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))
  have hmem {j : Fin (M+1)} (hj : j∈D) : A≤(j.val:ℤ) ∧ (j.val:ℤ)<B := by
    simpa [D,orderedFKTimeCutCells,A,B] using hj
  have hk (j : Fin (M+1)) (hj : j∈D) :
      ((((j.val:ℤ)-A).toNat:ℕ):ℤ)=(j.val:ℤ)-A :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hmem hj).1)
  have hc : D.card≤(B-A).toNat := by
    rw [←Finset.card_range ((B-A).toNat)]
    apply Finset.card_le_card_of_injOn (fun j=>((j.val:ℤ)-A).toNat)
    · intro j hj
      apply Finset.mem_range.mpr
      change ((j.val:ℤ)-A).toNat < (B-A).toNat
      have he := hk j hj
      have hf := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
      have hl := (hmem hj).2
      omega
    · intro i hi j hj hEq
      change ((i.val:ℤ)-A).toNat = ((j.val:ℤ)-A).toNat at hEq
      have he := hk i hi
      have hf := hk j hj
      exact Fin.ext (by omega)
  have hcc : (D.card:ℝ) ≤ ((B-A).toNat:ℝ) := by exact_mod_cast hc
  have hca : (((B-A).toNat:ℕ):ℝ) = (B:ℝ)-(A:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  have hlo : ((M:ℝ)+1)*a<(A:ℝ)+1 := by
    simpa [A,fkTimeBin,Nat.cast_add,Nat.cast_one] using
      Int.lt_floor_add_one (((M:ℝ)+1)*a)
  have hhi : (B:ℝ)≤((M:ℝ)+1)*b := by
    simpa [B,fkTimeBin,Nat.cast_add,Nat.cast_one] using
      Int.floor_le (((M:ℝ)+1)*b)
  rw [hca] at hcc
  nlinarith only [hcc,hlo,hhi]

section Prob

variable {V E : Type} [Fintype V] [Fintype E]

theorem orderedFKFreeAverage_indicator_eq_mass (s d : E→V) (J : E→ℝ)
    (A : (E→Bool)→Prop) :
    fkFreeAverage s d J (fun w=>if A w then (1:ℝ) else 0)=
      orderedFKEventMass s d J A / fkFreePartition s d J := by
  unfold fkFreeAverage orderedFKEventMass
  apply congrArg (· / fkFreePartition s d J)
  apply Finset.sum_congr (by ext w; simp)
  intro w _
  by_cases h : A w <;> simp [h]

theorem orderedFKFreeAverage_exists_le_sum {I : Type} (s d : E→V) (J : E→ℝ)
    (hJ : ∀ e,0≤J e) (D : Finset I) (A : I→(E→Bool)→Prop) :
    fkFreeAverage s d J (fun w=>@ite ℝ (∃ i∈D,A i w) (Classical.propDecidable _) 1 0)≤
      ∑ i∈D,fkFreeAverage s d J (fun w=>if A i w then (1:ℝ) else 0) := by
  simp_rw [orderedFKFreeAverage_indicator_eq_mass]
  rw [←Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (fkFreePartition_pos s d J hJ).le
  simpa only [true_and] using orderedFKEventMass_exists_le_sum s d J hJ D (fun _=>True) A

def orderedFKMarkTagRate (J : E→ℝ) (g : ℝ) : E⊕V→ℝ
  | .inl e=>2*J e
  | .inr _=>4*g

theorem orderedFKMarkTagRate_nonneg (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0≤g) (c : E⊕V) :
    0≤orderedFKMarkTagRate J g c := by
  cases c with
  | inl e => exact mul_nonneg (by norm_num) (hJ e)
  | inr x => exact mul_nonneg (by norm_num) hg

theorem orderedFKMeshHasMark_probability_le (M : ℕ) (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g) (c : E⊕V) (i : Fin (M+1)) :
    fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun w=>if orderedFKMeshHasMark w c i then (1:ℝ) else 0)≤
        orderedFKMarkTagRate J g c / ((M:ℝ)+1) := by
  cases c with
  | inl e =>
    have H := orderedFKMesh_prescribedMarks_probability_le M s d J hJ g hg {.inl (e,i)}
    rw [Finset.prod_singleton] at H
    convert H using 2
    · funext w
      by_cases he : w (.inl (e,i))=true <;>
        simp [orderedFKMeshHasMark,orderedFKPrescribedMarks,orderedFKMeshMarkBit,he]
    · rfl
  | inr x =>
    have H := orderedFKMesh_prescribedMarks_probability_le M s d J hJ g hg {.inr (x,i)}
    rw [Finset.prod_singleton] at H
    convert H using 2
    · funext w
      by_cases he : w (.inr (x,i))=false <;>
        simp [orderedFKMeshHasMark,orderedFKPrescribedMarks,orderedFKMeshMarkBit,he]
    · rfl

theorem orderedFKMeshDyadicOccupies_probability_le (M : ℕ) (s d : E→V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (z : OrderedFKDyadicIndex (E⊕V)) :
    fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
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
  have h := orderedFKFreeAverage_exists_le_sum (graphFKSrc s) (graphFKDst d)
    (graphFKCoupling M J g) (graphFKCoupling_nonneg M J g hg hJ) D
    (fun i w=>orderedFKMeshHasMark w z.1 i)
  have hCount := orderedFKTimeCutCells_card_le M a b
    (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hΔ : b-a=((2:ℝ)^z.2.1)⁻¹ := by
    unfold a b
    field_simp <;> ring
  rw [hΔ] at hCount
  have hRate := orderedFKMarkTagRate_nonneg J hJ g hg.le z.1
  calc
    _ ≤ ∑ i∈D,fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
          (fun w=>if orderedFKMeshHasMark w z.1 i then (1:ℝ) else 0) := by
      convert h using 2
      funext w
      by_cases hW : ∃ i∈D,orderedFKMeshHasMark w z.1 i <;> simp [hReg,hW]
    _ ≤ ∑ _i∈D,orderedFKMarkTagRate J g z.1 / ((M:ℝ)+1) :=
      Finset.sum_le_sum fun i _=>orderedFKMeshHasMark_probability_le M s d J hJ g hg z.1 i
    _ = (D.card:ℝ)*(orderedFKMarkTagRate J g z.1 / ((M:ℝ)+1)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (((M:ℝ)+1)*((2:ℝ)^z.2.1)⁻¹+1)*(orderedFKMarkTagRate J g z.1 / ((M:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right hCount (div_nonneg hRate (by positivity))
    _ = _ := by field_simp <;> ring

end Prob
end TFIMCKG
