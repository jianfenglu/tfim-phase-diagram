module
public import TFIMCKG.OrderedAmbientWeightedMultitime

/-! Concrete approximation registrations for full integrated sparse
observables and the exact normalized signed kernel. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal BigOperators

def orderedAmbientSparseRodApproximation (t : ℝ) (k : ℕ) (loc : Fin k→ℤ×ℤ) :
    OrderedAmbientRodApproximation loc (orderedRationalSparseTilt k loc t) where
  grid M := orderedRationalSparseTiltGrid M k loc t
  constant := Real.exp (|t| * (k:ℝ))*|t|
  bound := Real.exp (|t| * (k:ℝ))
  constant_nonneg := mul_nonneg (Real.exp_pos _).le (abs_nonneg t)
  measurable := orderedRationalSparseTilt_measurable k loc t
  finite M := orderedRationalSparseTiltGrid_finite M k loc t
  physical_bound := fun p _=>orderedRationalSparseTilt_bound k loc t _
  error := by
    intro M p h
    rw [abs_sub_comm]
    exact orderedSparseTiltGrid_error_of_defects M k loc t p (fun j=>h (loc j))

section Kernel
variable {V E H : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype E] [Fintype H]

def orderedPhysicalRationalKernel (loc : H→ℤ×ℤ) (g : ℝ≥0) (s d : E→V)
    (c : H→V) (K : ℝ) (T : OrderedRationalRodArray V→ℝ)
    (X : OrderedGlobalRationalPath) : ℝ :=
  orderedActualRationalInteriorKernel g s d c K T (fun (j,q)=>X (loc j,q))

def orderedAmbientKernelRodApproximation (loc : H→ℤ×ℤ) (g : ℝ≥0) (s d : E→V)
    (c : H→V) (K : ℝ) (T : OrderedRationalRodArray V→ℝ) (hT : Measurable T)
    (B : ℝ) (hB : 0≤B) (hTB : ∀ X,|T X|≤B) :
    OrderedAmbientRodApproximation loc (orderedPhysicalRationalKernel loc g s d c K T) where
  grid M := orderedRationalKernelGrid M loc g s d c K T
  constant := 2*B*Real.exp (2*(|K| *((Fintype.card E:ℝ)+(Fintype.card H:ℝ))))*|K|
  bound := B
  constant_nonneg := by positivity
  measurable := (orderedActualRationalInteriorKernel_measurable g s d c K T hT).comp
    (Measurable.of_eval (fun _=>measurable_pi_apply _))
  finite M := orderedRationalKernelGrid_finite M loc g s d c K T
  physical_bound := by
    intro p hp
    exact orderedActualRationalInteriorKernel_bound_read g s d c K T hT B hB hTB
      (fun j=>p (loc j)) (fun j=>hp (loc j))
  error := by
    intro M p hp
    rw [abs_sub_comm]
    exact orderedKernelGrid_error_of_defects M loc g s d c K T hT B hB hTB p (fun j=>hp (loc j))

end Kernel

def orderedAmbientFiniteRodApproximation (F : OrderedGlobalRationalPath→ℝ)
    (hF : OrderedFiniteRationalObservable F) (B : ℝ) (hB : ∀ X,|F X|≤B) :
    OrderedAmbientRodApproximation (Empty.elim : Empty→ℤ×ℤ) F where
  grid M := F
  constant := 0
  bound := B
  constant_nonneg := le_rfl
  measurable := orderedFiniteRationalObservable_measurable hF
  finite _ := hF
  physical_bound := fun p _=>hB _
  error := by simp

theorem orderedFiniteExteriorIndicator_pullback {I J : Type} (q : J→I)
    (D : Set (J→Bool)) (hD : D∈measurableCylinders (fun _ : J=>Bool)) :
    OrderedFiniteRationalObservable (((fun X : I→Bool=>X∘q) ⁻¹' D).indicator (1 : (I→Bool)→ℝ)) := by
  obtain ⟨S,C,_,rfl⟩ := (mem_measurableCylinders _).mp hD
  exact orderedFiniteRationalObservable_of_queries (fun z : S=>q z.val) (C.indicator 1)

theorem orderedAmbientRadius_add_tendsto (c : ℕ) :
    Tendsto (fun n : ℕ=>c+n+1) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (eventually_ge_atTop b).mono (fun n hn=>by omega)

end TFIMCKG
