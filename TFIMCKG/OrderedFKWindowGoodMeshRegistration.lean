module
public import TFIMCKG.OrderedFKWindowBadMeshProbability
public import TFIMCKG.OrderedFKWindowJointLimit

/-! The checked deterministic good-mesh graph identity follows from
excluding the actual finite window bad code events. The observed queries
need only be separated from each other, not assumed dyadic. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set Filter
open scoped Classical BigOperators Topology

variable {Γ V E I : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)]

def orderedFKWindowTagSet (f : E⊕V→Γ) : Finset Γ := Finset.univ.image f

def orderedFKWindowQueryCells (Q : Finset ℝ) (n : ℕ) : Finset ℕ :=
  insert 0 (insert (orderedFKDyadicMeshSize n)
    (Q.image (fun q=>(halfOpenCircleCell (orderedFKDyadicMeshSize n) q).val)))

theorem orderedFKWindowQueryCells_card_le (Q : Finset ℝ) (n : ℕ) :
    (orderedFKWindowQueryCells Q n).card≤Q.card+2 := by
  unfold orderedFKWindowQueryCells
  have h₁ := Finset.card_insert_le 0 (insert (orderedFKDyadicMeshSize n)
    (Q.image (fun q=>(halfOpenCircleCell (orderedFKDyadicMeshSize n) q).val)))
  have h₂ := Finset.card_insert_le (orderedFKDyadicMeshSize n)
    (Q.image (fun q=>(halfOpenCircleCell (orderedFKDyadicMeshSize n) q).val))
  have h₃ := Finset.card_image_le (s:=Q) (f:=fun q=>(halfOpenCircleCell (orderedFKDyadicMeshSize n) q).val)
  omega

theorem orderedFKWindowQueryCells_query_separated_eventually (Q : Finset ℝ)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1) :
    ∀ᶠ n in atTop,
      Set.InjOn (halfOpenCircleCell (orderedFKDyadicMeshSize n)) (Q:Set ℝ) ∧
      ∀ q∈Q,halfOpenCircleCell (orderedFKDyadicMeshSize n) q<Fin.last (orderedFKDyadicMeshSize n) := by
  let t := Q.orderEmbOfFin (k:=Q.card) rfl
  have hsur : Set.range t=Q := Q.range_orderEmbOfFin rfl
  have hu (i : Fin Q.card) : t i∈Set.Ico (0:ℝ) 1 := hQ _ (Q.orderEmbOfFin_mem rfl i)
  have hfine : Tendsto orderedFKDyadicMeshSize atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    have h : n<2^n := n.lt_two_pow_self
    unfold orderedFKDyadicMeshSize
    omega
  filter_upwards [hfine.eventually (eventually_exists_uniformMarkedBins t t.strictMono hu)] with n hn
  obtain ⟨m,hm,hmax,hcell⟩ := hn
  have he (i : Fin Q.card) : m i.castSucc=halfOpenCircleCell (orderedFKDyadicMeshSize n) (t i) := by
    apply Fin.ext
    have h := orderedHalfOpenCircleCell_intVal (M:=orderedFKDyadicMeshSize n) (hu i)
    have h' := congrArg Int.toNat h
    simpa [hcell i] using h'.symm
  constructor
  · intro x hx y hy hxy
    rw [←hsur] at hx hy
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    rw [←he i,←he j] at hxy
    exact congrArg t (Fin.ext (congrArg (fun z : Fin (Q.card+1)=>z.val) (hm.injective hxy)))
  · intro q hq
    have hr : q∈Set.range t := hsur.symm ▸ (show q∈(Q:Set ℝ) from hq)
    obtain ⟨i,rfl⟩ := hr
    rw [←he i,←hmax]
    exact hm (Fin.castSucc_lt_last _)

theorem orderedFKWindowBadMesh_excludes_queryMark
    (d : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool) (T : Finset Γ) (D : Finset ℕ) (n : ℕ)
    (hGood : C∉orderedFKWindowBadMesh d T D n) {a : Γ} (ha : a∈T)
    {t : ℝ} (ht : t∈orderedFKDecodedTimes d C a)
    (j : Fin (orderedFKDyadicMeshSize n+1)) (hj : j.val∈D)
    (hCell : t∈orderedFKDyadicCell n j.val) : False := by
  apply hGood
  apply Or.inr
  apply Or.inr
  apply Set.mem_iUnion.mpr
  exact ⟨(⟨a,ha⟩,⟨j.val,hj⟩),orderedFKDecodedTime_cell_occupied ht n j.val hCell⟩

theorem orderedFKWindowBadMesh_excludes_markClash
    (d : Γ→Bool) (C : OrderedFKDyadicIndex Γ→Bool) (T : Finset Γ) (D : Finset ℕ) (n : ℕ)
    (hGood : C∉orderedFKWindowBadMesh d T D n) {a b : Γ} (ha : a∈T) (hb : b∈T)
    {t u : ℝ} (ht : t∈orderedFKDecodedTimes d C a) (hu : u∈orderedFKDecodedTimes d C b)
    (hDiff : t≠u) (j : Fin (orderedFKDyadicMeshSize n+1))
    (htCell : t∈orderedFKDyadicCell n j.val) (huCell : u∈orderedFKDyadicCell n j.val) : False := by
  have hj : j.val<2^n := by simpa [orderedFKDyadicMeshSize_succ] using j.isLt
  apply hGood
  by_cases h : a=b
  · subst b
    apply Or.inl
    exact Set.mem_iUnion.mpr ⟨⟨a,ha⟩,
      orderedFKDecodedTimes_coarseClash_mem_pairTail d C a n j.val hj ht hu hDiff htCell huCell⟩
  · apply Or.inr
    apply Or.inl
    exact Set.mem_iUnion.mpr ⟨(⟨a,ha⟩,⟨b,hb⟩),
      orderedFKDecodedTimes_crossTag_sameBin_mem_pairEvent d C h n j.val hj ht hu htCell huCell⟩

theorem orderedFKWindowGoodMesh_phase_data (f : E⊕V→Γ) (d : Γ→Bool)
    (C : OrderedFKDyadicIndex Γ→Bool) (w : PoissonIIDMarks ((E⊕V)×ℝ))
    (Q : Finset ℝ) (n : ℕ)
    (hW : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1)
    (hQ : ∀ t∈Q,t∈Set.Ico (0:ℝ) 1)
    (hDecoded : ∀ j : Fin w.1,(w.2 j).2∈orderedFKDecodedTimes d C (f (w.2 j).1))
    (hQuerySep : Set.InjOn (halfOpenCircleCell (orderedFKDyadicMeshSize n)) (Q:Set ℝ))
    (hQueryLast : ∀ q∈Q,halfOpenCircleCell (orderedFKDyadicMeshSize n) q<Fin.last (orderedFKDyadicMeshSize n))
    (hGood : C∉orderedFKWindowBadMesh d (orderedFKWindowTagSet f) (orderedFKWindowQueryCells Q n) n) :
    StrictMono (halfOpenCircleCell (orderedFKDyadicMeshSize n)∘circleGraphPhases w Q) ∧
      ∀ i,halfOpenCircleCell (orderedFKDyadicMeshSize n) (circleGraphPhases w Q i)<
        Fin.last (orderedFKDyadicMeshSize n) := by
  let M := orderedFKDyadicMeshSize n
  let cell := halfOpenCircleCell M
  let P := circleGraphTimeSet w Q
  let t := circleGraphPhases w Q
  have pr (i : Fin P.card) : t i∈P := P.orderEmbOfFin_mem rfl i
  have casesP {x : ℝ} (hx : x∈P) : x∈Q ∨ ∃ j : Fin w.1,(w.2 j).2=x := by
    rcases Finset.mem_union.mp hx with h|h
    · exact .inl h
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact .inr ⟨j,hj⟩
  have hu {x : ℝ} (hx : x∈P) : x∈Set.Ico (0:ℝ) 1 := by
    rcases casesP hx with h|⟨j,rfl⟩
    · exact hQ _ h
    · exact hW j
  have hTag (j : Fin w.1) : f (w.2 j).1∈orderedFKWindowTagSet f := by
    exact Finset.mem_image.mpr ⟨(w.2 j).1,Finset.mem_univ _,rfl⟩
  have hQueryBin {x : ℝ} (hx : x∈Q) :
      (cell x).val∈orderedFKWindowQueryCells Q n := by
    unfold orderedFKWindowQueryCells
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  have hMark_not_query {x : ℝ} (hx : x∈Q) (j : Fin w.1) (he : cell (w.2 j).2=cell x) : False := by
    exact orderedFKWindowBadMesh_excludes_queryMark d C _ _ n hGood (hTag j) (hDecoded j)
      (cell x) (hQueryBin hx) ((orderedFKDyadicHalfOpenCell_iff n (hW j) _).1 he)
  have hInj : Set.InjOn cell (P:Set ℝ) := by
    intro x hx y hy hxy
    rcases casesP hx with hx|⟨j,rfl⟩ <;> rcases casesP hy with hy|⟨k,rfl⟩
    · exact hQuerySep hx hy hxy
    · exact (hMark_not_query hx k hxy.symm).elim
    · exact (hMark_not_query hy j hxy).elim
    · by_contra hd
      exact orderedFKWindowBadMesh_excludes_markClash d C _ _ n hGood (hTag j) (hTag k)
        (hDecoded j) (hDecoded k) hd (cell (w.2 j).2)
        ((orderedFKDyadicHalfOpenCell_iff n (hW j) _).1 rfl)
        ((orderedFKDyadicHalfOpenCell_iff n (hW k) _).1 hxy.symm)
  constructor
  · intro i j hij
    have hxy : t i<t j := (P.orderEmbOfFin (k:=P.card) rfl).strictMono hij
    have hlo : fkTimeBin (M+1) (t i)≤fkTimeBin (M+1) (t j) :=
      Int.floor_mono (mul_le_mul_of_nonneg_left hxy.le (by positivity))
    rw [←orderedHalfOpenCircleCell_intVal (M:=M) (hu (pr i)),
      ←orderedHalfOpenCircleCell_intVal (M:=M) (hu (pr j))] at hlo
    have hle : cell (t i)≤cell (t j) := by exact_mod_cast hlo
    exact lt_of_le_of_ne hle (fun h=>hxy.ne (hInj (pr i) (pr j) h))
  · intro i
    rcases casesP (pr i) with hq|⟨j,hj⟩
    · exact hQueryLast _ hq
    · by_contra hNo
      have he : cell (w.2 j).2=Fin.last M := by
        rw [hj]
        exact le_antisymm (Fin.le_last _) (le_of_not_gt hNo)
      have hLast : (Fin.last M).val∈orderedFKWindowQueryCells Q n := by
        unfold orderedFKWindowQueryCells
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      exact orderedFKWindowBadMesh_excludes_queryMark d C _ _ n hGood (hTag j) (hDecoded j)
        (Fin.last M) hLast ((orderedFKDyadicHalfOpenCell_iff n (hW j) _).1 he)

end TFIMCKG
