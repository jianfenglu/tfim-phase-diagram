module
public import TFIMCKG.DisorderedLiftedTouchedEdges
public import TFIMCKG.DisorderedCollarBudget
/-! Degree and collar-edge counts for the exact local free/pin/collar
classification. All three center contributions inject jointly into
the same four incident open-square bonds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
variable {N : ℕ}

theorem disorderedTouchedDegree_bound {b : Boundary} (U : Finset (Site N))
    (x : U) (r : ℕ) (T : Finset U) (c : DisorderedOpenBallChart b x.1 (r+1))
    (y : Site N) :
    Fintype.card
      {e : DisorderedTouchedIndex b U (disorderedLocalFreeSites U (disorderedLatticeDistance b) x r T)
        // y∈e.val}≤4 := by
  let lift := disorderedLiftTouchedBond U x r T c
  let E := {e : DisorderedTouchedIndex b U (disorderedLocalFreeSites U (disorderedLatticeDistance b) x r T)
    // y∈e.val}
  let f (e : E) : {e : SpinSpatialBond c.side .free // disorderedBallChartTotal c y∈e.val} :=
    ⟨lift e.1,disorderedLiftTouchedBond_mem U x r T c e.1 y e.2⟩
  have hinj : Function.Injective f := by
    intro e e' h
    apply Subtype.ext
    exact lift.injective (congrArg (fun z : {e : SpinSpatialBond c.side .free //
      disorderedBallChartTotal c y∈e.val}=>z.val) h)
  exact (Fintype.card_le_of_injective f hinj).trans (disorderedFreeSquare_degree _)

set_option maxHeartbeats 600000 in
theorem disorderedSafeSite_budgets {b : Boundary} (U : Finset (Site N)) (x : U) (r : ℕ) (T : Finset U)
    (hSafe : ∀ z,disorderedLatticeDistance b x.1 z≤r+1→z∈U)
    (hx : x∉T) (c : DisorderedOpenBallChart b x.1 (r+1)) :
    let P := disorderedLocalFreeSites U (disorderedLatticeDistance b) x r T
    let hSep := disorderedLocalFreeSites_separated b U (disorderedLatticeDistance b) x r T
      (disorderedEdge_distance_step b x.1) hSafe
    let src (e : DisorderedTouchedInner b U P hSep) : P := ⟨_,e.2.1⟩
    let dst (e : DisorderedTouchedInner b U P hSep) : P := ⟨_,e.2.2⟩
    let pin (e : DisorderedTouchedPins b U P hSep T) := disorderedTouchedIn b U P hSep e.1
    let collar (e : DisorderedTouchedCollar b U P hSep T) := disorderedTouchedIn b U P hSep e.1
    let x₀ : P := ⟨x,(disorderedLocalFreeSites_mem U (disorderedLatticeDistance b) x x r T).2 ⟨by simp,hx⟩⟩
    Fintype.card (DisorderedTouchedCollar b U P hSep T)≤16*(r+1) ∧
      (Finset.univ.filter (fun e=>(src e=x₀ ∧ dst e≠x₀)∨(dst e=x₀ ∧ src e≠x₀))).card+
      (Finset.univ.filter (fun e=>pin e=x₀)).card+(Finset.univ.filter (fun e=>collar e=x₀)).card≤4 := by
  intro P hSep src dst pin collar x₀
  let EI := DisorderedTouchedInner b U P hSep
  let EP := DisorderedTouchedPins b U P hSep T
  let EC := DisorderedTouchedCollar b U P hSep T
  let D := (Finset.univ : Finset (Site N)).filter
      (fun y=>disorderedLatticeDistance b x.1 y=r+1)
  let ledger := disorderedTouchedLedger b U P hSep T
  let out (e : EC) : D :=
    ⟨(disorderedTouchedOut b U P hSep e.1).1.1,by
      have hCollar := (disorderedLocalCross_on_shell b U (disorderedLatticeDistance b) x r T
        (disorderedEdge_distance_step b x.1) hSafe e).2
      simpa [D,disorderedLocalCollar] using hCollar⟩
  have hCardD : Fintype.card D≤4*(r+1) := by
    rw [Fintype.card_coe]
    exact disorderedActiveOuterCollar_card b x.1 r D (fun y hy=>(Finset.mem_filter.mp hy).2) c
  have hFiber (y : D) : (Finset.univ.filter (fun e : EC=>out e=y)).card≤4 := by
    let I := Finset.univ.filter (fun e : EC=>out e=y)
    let f (e : I) : {a : DisorderedTouchedIndex b U P // y.1∈a.1} := by
      refine ⟨ledger (.inr (.inr e.1)),?_⟩
      rw [disorderedTouchedLedger_collar]
      have he : (out e.1).1=y.1 := congrArg (fun y : D=>y.1) (Finset.mem_filter.mp e.2).2
      change (disorderedTouchedOut b U P hSep e.1.1).1.1=y.1 at he
      rw [←he]
      simp
    have hInj : Function.Injective f := by
      intro e e' h
      apply Subtype.ext
      have hh := ledger.injective (congrArg (fun z : {a : DisorderedTouchedIndex b U P // y.1∈a.1}=>z.1) h)
      exact Sum.inr.inj (Sum.inr.inj hh)
    rw [←Fintype.card_coe]
    exact (Fintype.card_le_of_injective f hInj).trans (disorderedTouchedDegree_bound U x r T c y.1)
  constructor
  · exact (disorderedCollar_edge_card_le out hFiber).trans (by omega)
  · let I := (Finset.univ : Finset EI).filter
      (fun e=>(src e=x₀ ∧ dst e≠x₀)∨(dst e=x₀ ∧ src e≠x₀))
    let J := (Finset.univ : Finset EP).filter (fun e=>pin e=x₀)
    let L := (Finset.univ : Finset EC).filter (fun e=>collar e=x₀)
    let e : (I ⊕ (J ⊕ L))↪(EI ⊕ (EP ⊕ EC)) :=
      (Function.Embedding.subtype _).sumMap ((Function.Embedding.subtype _).sumMap
        (Function.Embedding.subtype _))
    let f (z : I ⊕ (J ⊕ L)) : {a : DisorderedTouchedIndex b U P // x.1∈a.1} := by
      refine ⟨ledger (e z),?_⟩
      rcases z with u|u|u
      · change x.1∈(ledger (.inl u.1)).1
        rw [disorderedTouchedLedger_inner]
        have hu := (Finset.mem_filter.mp u.2).2
        rcases hu with h|h
        · apply Finset.mem_insert.mpr
          left
          exact (congrArg (fun z : P=>z.1.1) h.1).symm
        · apply Finset.mem_insert.mpr
          right
          exact Finset.mem_singleton.mpr ((congrArg (fun z : P=>z.1.1) h.1).symm)
      · change x.1∈(ledger (.inr (.inl u.1))).1
        rw [disorderedTouchedLedger_pin]
        apply Finset.mem_insert.mpr
        left
        exact (congrArg (fun z : P=>z.1.1) (Finset.mem_filter.mp u.2).2).symm
      · change x.1∈(ledger (.inr (.inr u.1))).1
        rw [disorderedTouchedLedger_collar]
        apply Finset.mem_insert.mpr
        left
        exact (congrArg (fun z : P=>z.1.1) (Finset.mem_filter.mp u.2).2).symm
    have hInj : Function.Injective f := by
      intro a bh h
      apply e.injective
      apply ledger.injective
      exact congrArg (fun z : {a : DisorderedTouchedIndex b U P // x.1∈a.1}=>z.1) h
    have hC := (Fintype.card_le_of_injective f hInj).trans
      (disorderedTouchedDegree_bound U x r T c x.1)
    change I.card+J.card+L.card≤4
    simp only [Fintype.card_sum,Fintype.card_coe] at hC
    omega

end TFIMCKG
