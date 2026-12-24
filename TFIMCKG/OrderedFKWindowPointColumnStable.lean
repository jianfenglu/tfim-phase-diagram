module
public import TFIMCKG.OrderedFKWindowPointColumn

/-! Good meshes and arbitrary supported finite mark samples agree on
point-to-whole-column hits. This strengthens the existing timed-pair
and whole-column-to-whole-column registrations. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology BigOperators

variable {V E : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)]

omit [MeasurableSingletonClass (E⊕V)] in
theorem orderedFKWindowPointColumn_stable_under_supported_marks (s d : E→V) (P : Set V)
    (w : PoissonIIDMarks ((E⊕V)×ℝ)) (Q : Finset ℝ)
    (hW : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (x : CircleGraphQuery V Q) :
    ∀ᶠ M : ℕ in atTop,
      orderedFKWindowPointColumnMesh s d P x.1 x.2.val (graphPoissonSampleOpen w.2 M) ↔
        orderedFKWindowPointColumnCircle s d P Q x w := by
  let T := circleGraphTimeSet w Q
  let t := circleGraphPhases w Q
  have hsur : Set.range t=T := T.range_orderEmbOfFin rfl
  have hunit (i : Fin T.card) : t i∈Set.Ico (0:ℝ) 1 := by
    have hi : t i∈T := T.orderEmbOfFin_mem rfl i
    rcases Finset.mem_union.mp hi with h|h
    · exact hQ _ h
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact hj ▸ hW j
  have hmark (j : Fin w.1) : (w.2 j).2∈Set.range t := by
    rw [hsur]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hMonotone : StrictMono t := (T.orderEmbOfFin rfl).strictMono
  filter_upwards [eventually_circleSampleGridBits_eq_marked w.2 t hMonotone hunit hmark]
    with M hM
  obtain ⟨m,hm,hmax,hcell,_⟩ := hM
  apply orderedFKWindowPointColumn_eq_at_goodMesh s d P w Q x M hW hQ
  · intro i j hij
    change halfOpenCircleCell M (t i) < halfOpenCircleCell M (t j)
    rw [←hcell i,←hcell j]
    apply hm
    change i.val < j.val
    exact hij
  · intro i
    change halfOpenCircleCell M (t i)<Fin.last M
    rw [←hcell i,←hmax]
    exact hm (Fin.castSucc_lt_last i)

omit [MeasurableSingletonClass (E⊕V)] in
theorem orderedFKWindowPointColumn_eventual_supported_sample
    (s t : E→V) (P : Set V) (w : PoissonIIDMarks ((E⊕V)×ℝ)) (Q : Finset ℝ)
    (hW : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (x : CircleGraphQuery V Q) :
    (∀ᶠ n : ℕ in atTop,orderedFKWindowPointColumnDyadic s t P x.1 x.2.val
      (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) n) ↔
      orderedFKWindowPointColumnCircle s t P Q x w := by
  have hmesh : Tendsto orderedFKDyadicMeshSize atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    have h : n<2^n := n.lt_two_pow_self
    unfold orderedFKDyadicMeshSize
    omega
  have h := hmesh.eventually (orderedFKWindowPointColumn_stable_under_supported_marks s t P w Q hW hQ x)
  have he : ∀ᶠ n in atTop,
      orderedFKWindowPointColumnDyadic s t P x.1 x.2.val (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) n ↔
        orderedFKWindowPointColumnCircle s t P Q x w := by
    filter_upwards [h] with n hn
    unfold orderedFKWindowPointColumnDyadic
    rw [orderedFKDyadicCodeMeshOpen_physical w hW]
    exact hn
  constructor
  · intro hc
    obtain ⟨n,hEq,hn⟩ := (he.and hc).exists
    exact hEq.mp hn
  · intro hc
    exact he.mono (fun _ h=>h.mpr hc)

theorem orderedFKWindowPointColumn_dyadic_eq_eventual_on_goodMesh
    (s t : E→V) (P : Set V) (Q : Finset ℝ)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (C : OrderedFKAmbientDyadicCode) (hC : OrderedFKAmbientSimpleDecoded C) (f : E⊕V→OrderedFKAmbientTag)
    (hf : ∀ u,orderedFKAmbientIsDeath (f u)=orderedFKTagIsDeath u)
    (n : ℕ)
    (hQuerySep : Set.InjOn (halfOpenCircleCell (orderedFKDyadicMeshSize n)) (Q:Set ℝ))
    (hQueryLast : ∀ q∈Q,halfOpenCircleCell (orderedFKDyadicMeshSize n) q<Fin.last (orderedFKDyadicMeshSize n))
    (hGood : C∉orderedFKWindowBadMesh orderedFKAmbientIsDeath
        (orderedFKWindowTagSet f) (orderedFKWindowQueryCells Q n) n)
    (x : CircleGraphQuery V Q) :
    orderedFKWindowPointColumnDyadic s t P x.1 x.2.val (orderedFKDyadicRestrict f C) n ↔
      ∀ᶠ j : ℕ in atTop,orderedFKWindowPointColumnDyadic s t P x.1 x.2.val (orderedFKDyadicRestrict f C) j := by
  obtain ⟨w,hw⟩ := orderedFKWindowDecodedSample_exists C hC f
  have hD (j : Fin w.1) : (w.2 j).2∈orderedFKDecodedTimes orderedFKAmbientIsDeath C (f (w.2 j).1) :=
    (hw (w.2 j)).1 ⟨j,rfl⟩
  have hW (j : Fin w.1) : (w.2 j).2∈Set.Ico (0:ℝ) 1 := orderedFKDecodedTime_mem_unit (hD j)
  rw [orderedFKWindowDecodedSample_code_eq C hC f hf w hw]
  obtain ⟨hord,hlast⟩ := orderedFKWindowGoodMesh_phase_data f orderedFKAmbientIsDeath C w Q n
    hW hQ hD hQuerySep hQueryLast hGood
  have hm : orderedFKWindowPointColumnDyadic s t P x.1 x.2.val
      (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) n ↔
      orderedFKWindowPointColumnCircle s t P Q x w := by
    unfold orderedFKWindowPointColumnDyadic
    rw [orderedFKDyadicCodeMeshOpen_physical w hW]
    exact orderedFKWindowPointColumn_eq_at_goodMesh s t P w Q x _ hW hQ hord hlast
  exact hm.trans
    (orderedFKWindowPointColumn_eventual_supported_sample s t P w Q hW hQ x).symm

end TFIMCKG
