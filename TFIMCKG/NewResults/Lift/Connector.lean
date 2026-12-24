module

public import TFIMCKG.NewResults.Lift.Arm
public import TFIMCKG.NewResults.Lift.Donor
import TFIMCKG.NewResults.Currents.Visits

/-!
# A weld rules out opposite sheet labels

Appendix J.10.2, pp. 144–145, L5488–5492. Choose the two spatial
arms using the first graph. After correcting the labels by the chart
potential, the whole donor rods identify the actual visit times with
time zero, where the donor path joins them.
-/

public section
namespace TFIMCKG
open scoped Classical

variable {w n M : ℕ} [NeZero n]
  {P U : GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M → Bool}
  {u v : GraphFKVertex (CylinderVertex w n) M}

/-- The adjusted sheet label is constant along retained edges of any subgraph. -/
theorem fkTwistCompatible.chart_color
    {x : SpinConfig (GraphFKVertex (CylinderVertex w n) M)}
    (hx : fkTwistCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap w n M) U x) (z : CylinderVertex w n) (hle : P ≤ U) :
    fkColorCompatible (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (fun e => P e && decide (InChart z e)) (fun y => x y ^^ chartPotential z y.1) := by
  intro e he
  obtain ⟨hp,hc⟩ := Bool.and_eq_true_iff.mp he
  simp only [hx e (Bool.le_iff_imp.mp (hle e) hp), chartPotential_edge z e (of_decide_eq_true hc)]
  exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) by decide) _ _ _

/-- The choice of arms precedes the donor quantifier. If the donor welds
these two projections in the chart, no labeling of their union can
separate the original pair of vertices on a common rod. -/
theorem exists_chart_arms (hn : 2 ≤ n) (hu : SpansLevel P u) (hv : SpansLevel P v)
    (he : u.1 = v.1) :
    ∃ A B, ChartArm u.1 A ∧ ChartArm u.1 B ∧ ∀ U, Weld u.1 A B U →
      ¬sheetSplit (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (transverseSwap w n M) (P ⊔ U) u v := by
  have hA := hu.chartArm hn rfl
  have hB := hv.chartArm hn he.symm
  refine ⟨_,_,hA,hB,?_⟩
  rintro U ⟨a,ha,b,hb,hvert,hjoin⟩ ⟨x,hx,hne⟩
  let f := fun y => x y ^^ chartPotential u.1 y.1
  have hp := hx.chart_color u.1 (show P ≤ P ⊔ U from le_sup_left)
  have hd := hx.chart_color u.1 (show U ≤ P ⊔ U from le_sup_right)
  have hfull : allVertical {a,b} (fun e => U e && decide (InChart u.1 e)) := by
    intro r hr t
    have h : r.2 ≠ cutLevel u.1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl|rfl
      · exact hA.2.1 _ ha
      · exact hB.2.1 _ hb
    exact Bool.and_eq_true_iff.mpr ⟨hvert r hr t,decide_eq_true ⟨h,h⟩⟩
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have hf : f u = f v := calc
    f u = f (a,i) := fkIntrinsicConnected_color_eq hp hi
    _ = f (a,0) := hfull.color_eq hd (x := (a,i)) (y := (a,0)) (by simp) rfl
    _ = f (b,0) := fkIntrinsicConnected_color_eq hd hjoin
    _ = f (b,j) := hfull.color_eq hd (x := (b,0)) (y := (b,j)) (by simp) rfl
    _ = f v := (fkIntrinsicConnected_color_eq hp hj).symm
  apply hne
  simpa only [f, he, Bool.xor_left_inj] using hf

end TFIMCKG
