module
public import TFIMCKG.OrderedFKDyadicCode
public import TFIMCKG.OrderedFKMarkedInsertionCount

/-! Literal coarse dyadic bits of the physical mesh. The thresholds
are the mesh bins of the real endpoints, not rounded query times
treated as exact. For each finite physical sample, comparisons against
the finitely many marks stabilize, including a mark at an endpoint. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology

section Time

theorem orderedHalfOpenCircleCell_intVal {M : ℕ} {t : ℝ}
    (ht : t∈Set.Ico (0:ℝ) 1) :
    ((halfOpenCircleCell M t).val:ℤ)=fkTimeBin (M+1) t := by
  have hB := fkTimeBin_bounds (Nat.succ_pos M) ht.1 ht.2
  unfold halfOpenCircleCell
  rw [dite_eq_left ht]
  exact Int.toNat_of_nonneg hB.1

theorem orderedFKTimeBin_eventually_cut_mem (t a b : ℝ) :
    ∀ᶠ M : ℕ in atTop,
      (fkTimeBin (M+1) a≤fkTimeBin (M+1) t ∧
        fkTimeBin (M+1) t<fkTimeBin (M+1) b) ↔ (a≤t ∧ t<b) := by
  let X : Bool⊕Bool→ℝ := fun i=>match i with
    | .inl false => t
    | .inl true => a
    | .inr _ => b
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_fkTimeBin_preserves_order X)
  have hmono (m : ℕ) {u v : ℝ} (h : u≤v) : fkTimeBin m u≤fkTimeBin m v := by
    unfold fkTimeBin
    exact Int.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))
  filter_upwards [eventually_ge_atTop N] with M hM
  have h := hN (M+1) (by omega)
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨?_,?_⟩
    · by_contra hc
      exact (not_lt_of_ge h₁) (h (.inl false) (.inl true) (lt_of_not_ge hc))
    · by_contra hc
      exact (not_le_of_gt h₂) (hmono _ (le_of_not_gt hc))
  · rintro ⟨h₁,h₂⟩
    exact ⟨hmono _ h₁,h (.inl false) (.inr false) h₂⟩

end Time

section Graph
variable {V E : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]

def orderedFKMeshHasMark {M : ℕ} (ω : GraphFKEdge V E M→Bool)
    (c : E⊕V) (j : Fin (M+1)) : Prop :=
  match c with
  | .inl e => ω (.inl (e,j))=true
  | .inr x => ω (.inr (x,j))=false

def orderedFKTagIsDeath : E⊕V→Bool
  | .inl _ => false
  | .inr _ => true

def orderedFKMeshDyadicOccupies (M : ℕ) (ω : GraphFKEdge V E M→Bool)
    (z : OrderedFKDyadicIndex (E⊕V)) : Prop :=
  ∃ j : Fin (M+1),
    fkTimeBin (M+1) ((z.2.2:ℝ)/(2:ℝ)^z.2.1) ≤ (j.val:ℤ) ∧
    (j.val:ℤ) < fkTimeBin (M+1) (((z.2.2:ℝ)+1)/(2:ℝ)^z.2.1) ∧
    orderedFKMeshHasMark ω z.1 j

def orderedFKMeshDyadicCode (M : ℕ) (ω : GraphFKEdge V E M→Bool)
    (z : OrderedFKDyadicIndex (E⊕V)) : Bool :=
  if orderedFKTagIsDeath z.1 then !(decide (orderedFKMeshDyadicOccupies M ω z))
  else decide (orderedFKMeshDyadicOccupies M ω z)

theorem orderedFKMeshHasMark_poisson_iff {k M : ℕ} (w : Fin k→(E⊕V)×ℝ)
    (c : E⊕V) (j : Fin (M+1)) :
    orderedFKMeshHasMark (graphPoissonSampleOpen w M) c j ↔
      ∃ l : Fin k,(w l).1=c ∧ halfOpenCircleCell M (w l).2=j := by
  rw [←orderedCircleSampleGridBits_true_iff w (c,j)]
  cases c
  · rfl
  · show (!(circleSampleGridBits w M (.inr _,j)))=false ↔ _
    cases (circleSampleGridBits w M (.inr _,j)) <;> decide

theorem orderedFKMeshDyadicOccupies_eventually (w : PoissonIIDMarks ((E⊕V)×ℝ))
    (hw : ∀ i : Fin w.1,(w.2 i).2∈Set.Ico (0:ℝ) 1)
    (z : OrderedFKDyadicIndex (E⊕V)) :
    ∀ᶠ M : ℕ in atTop,
      orderedFKMeshDyadicOccupies M (graphPoissonSampleOpen w.2 M) z ↔
        orderedFKMarkOccupies id w z := by
  have h : ∀ᶠ M : ℕ in atTop, ∀ i : Fin w.1,
      (fkTimeBin (M+1) ((z.2.2:ℝ)/(2:ℝ)^z.2.1) ≤ fkTimeBin (M+1) (w.2 i).2 ∧
       fkTimeBin (M+1) (w.2 i).2 < fkTimeBin (M+1) (((z.2.2:ℝ)+1)/(2:ℝ)^z.2.1)) ↔
       (w.2 i).2∈orderedFKDyadicCell z.2.1 z.2.2 := by
    apply eventually_all.mpr
    intro i
    exact orderedFKTimeBin_eventually_cut_mem _ _ _
  filter_upwards [h] with M hM
  constructor
  · rintro ⟨j,h₁,h₂,h3⟩
    obtain ⟨i,hi,hj⟩ := (orderedFKMeshHasMark_poisson_iff w.2 z.1 j).mp h3
    refine ⟨i,hi,(hM i).mp ?_⟩
    rw [←orderedHalfOpenCircleCell_intVal (M:=M) (hw i),hj]
    exact ⟨h₁,h₂⟩
  · rintro ⟨i,hi,ht⟩
    have h' := (hM i).mpr ht
    rw [←orderedHalfOpenCircleCell_intVal (M:=M) (hw i)] at h'
    exact ⟨halfOpenCircleCell M (w.2 i).2,h'.1,h'.2,
      (orderedFKMeshHasMark_poisson_iff w.2 z.1 _).mpr ⟨i,hi,rfl⟩⟩

theorem orderedFKMeshDyadicCode_eventually (w : PoissonIIDMarks ((E⊕V)×ℝ))
    (hw : ∀ i : Fin w.1,(w.2 i).2∈Set.Ico (0:ℝ) 1)
    (S : Finset (OrderedFKDyadicIndex (E⊕V))) :
    ∀ᶠ M : ℕ in atTop, ∀ z∈S,
      orderedFKMeshDyadicCode M (graphPoissonSampleOpen w.2 M) z=
        orderedFKDyadicOpenCode id orderedFKTagIsDeath w z := by
  have hs : ∀ᶠ M : ℕ in atTop, ∀ z : S,
      orderedFKMeshDyadicOccupies M (graphPoissonSampleOpen w.2 M) z.val ↔
        orderedFKMarkOccupies id w z.val := by
    apply eventually_all.mpr
    intro z
    exact orderedFKMeshDyadicOccupies_eventually w hw z.val
  filter_upwards [hs] with M hM z hz
  have h := hM ⟨z,hz⟩
  by_cases ht : orderedFKMarkOccupies id w z
  · simp [orderedFKMeshDyadicCode,orderedFKDyadicOpenCode,ht,h.mpr ht]
  · have hn := mt h.mp ht
    simp [orderedFKMeshDyadicCode,orderedFKDyadicOpenCode,ht,hn]

end Graph
end TFIMCKG
