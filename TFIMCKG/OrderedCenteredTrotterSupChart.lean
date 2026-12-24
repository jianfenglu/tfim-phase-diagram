module
public import TFIMCKG.OrderedFKTorusComparisonRange
public import TFIMCKG.OrderedTrotterSupMetric
public import TFIMCKG.DisorderedTorusBallChart
public import TFIMCKG.OrderedFKChartRadialTests

/-! Exact centered spatial sup-ball chart in the original periodic
Trotter mesh. The time coordinate remains literal and unrestricted. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedTorusCenterOffset {R L : ℕ} [NeZero L] (h : 2*R+3≤L) (x : Site L) : Site L :=
  let c := criticalTorusInner h (criticalBoxCenter R)
  (x.1-c.1,x.2-c.2)

theorem orderedTorusCoordinate_translate {L : ℕ} [NeZero L] (a x y : Fin L) :
    disorderedCoordinateDistance .periodic (x+a) (y+a)=disorderedCoordinateDistance .periodic x y := by
  simp only [disorderedCoordinateDistance_periodic_sub,add_sub_add_right_eq_sub]

theorem orderedTorusCenterChart_metric_at_center {R L : ℕ} [NeZero L] (h : 2*R+3≤L)
    (M : ℕ) (q : FKTrotterVertex L M) (z : FKTrotterVertex (2*R+1) M) :
    orderedTrotterSupMetric .periodic q (orderedTorusCompareVertex h M (orderedTorusCenterOffset h q.1) z)=
      orderedTrotterSupMetric .free (criticalBoxCenter R,q.2) z := by
  let c := criticalTorusInner h (criticalBoxCenter R)
  let o := orderedTorusCenterOffset h q.1
  have hc : criticalSiteTranslate o c=q.1 := disorderedCenteredTorusChart_center h q.1
  have h₀ (y : Fin (2*R+1)) :
      min (Nat.dist (R+1) (1+y.val)) (L-Nat.dist (R+1) (1+y.val))=Nat.dist R y.val := by
    have hy := y.isLt
    unfold Nat.dist
    simp only [min_def]
    split_ifs <;> omega
  unfold orderedTrotterSupMetric
  have hcx : c.1+o.1=q.1.1 := congrArg Prod.fst hc
  have hcy : c.2+o.2=q.1.2 := congrArg Prod.snd hc
  change max (disorderedCoordinateDistance .periodic q.1.1 ((criticalTorusInner h z.1).1+o.1))
      (disorderedCoordinateDistance .periodic q.1.2 ((criticalTorusInner h z.1).2+o.2))=_
  rw [←hcx,←hcy]
  rw [orderedTorusCoordinate_translate,orderedTorusCoordinate_translate]
  change max
      (min (Nat.dist (R+1-R+R) (R+1-R+z.1.1.val)) (L-Nat.dist (R+1-R+R) (R+1-R+z.1.1.val)))
      (min (Nat.dist (R+1-R+R) (R+1-R+z.1.2.val)) (L-Nat.dist (R+1-R+R) (R+1-R+z.1.2.val))) =
      max (Nat.dist R z.1.1.val) (Nat.dist R z.1.2.val)
  rw [show R+1-R=1 by omega,show 1+R=R+1 by omega,h₀,h₀]

theorem orderedCenteredSup_chart_covers {R L : ℕ} [NeZero L] (h : 2*R+3≤L)
    (M : ℕ) (q z : FKTrotterVertex L M)
    (hz : orderedTrotterSupMetric .periodic q z≤R) :
    z∈Set.range (orderedTorusCompareVertex h M (orderedTorusCenterOffset h q.1)) := by
  let c := criticalTorusInner h (criticalBoxCenter R)
  let o := orderedTorusCenterOffset h q.1
  let p := (criticalSiteTranslate o).symm z.1
  have hc : criticalSiteTranslate o c=q.1 := disorderedCenteredTorusChart_center h q.1
  have hp : criticalSiteTranslate o p=z.1 := (criticalSiteTranslate o).apply_symm_apply _
  have h₁ : disorderedCoordinateDistance .periodic c.1 p.1≤R := by
    have he := orderedTorusCoordinate_translate o.1 c.1 p.1
    rw [show c.1+o.1=q.1.1 from congrArg Prod.fst hc,
      show p.1+o.1=z.1.1 from congrArg Prod.fst hp] at he
    exact he ▸ (le_max_left _ _).trans (show max
      (disorderedCoordinateDistance .periodic q.1.1 z.1.1)
      (disorderedCoordinateDistance .periodic q.1.2 z.1.2)≤R from hz)
  have h₂ : disorderedCoordinateDistance .periodic c.2 p.2≤R := by
    have he := orderedTorusCoordinate_translate o.2 c.2 p.2
    rw [show c.2+o.2=q.1.2 from congrArg Prod.snd hc,
      show p.2+o.2=z.1.2 from congrArg Prod.snd hp] at he
    exact he ▸ (le_max_right _ _).trans (show max
      (disorderedCoordinateDistance .periodic q.1.1 z.1.1)
      (disorderedCoordinateDistance .periodic q.1.2 z.1.2)≤R from hz)
  have hRange (x y : Fin L) (hx : x.val=R+1)
      (hxy : disorderedCoordinateDistance .periodic x y≤R) : 1≤y.val ∧ y.val≤2*R+1 := by
    have hy := y.isLt
    unfold disorderedCoordinateDistance Nat.dist at hxy
    simp only [min_def] at hxy
    split_ifs at hxy <;> omega
  have hc₁ : c.1.val=R+1 := by change R+1-R+R=R+1; omega
  have hc₂ : c.2.val=R+1 := hc₁
  have hP₁ := hRange c.1 p.1 hc₁ h₁
  have hP₂ := hRange c.2 p.2 hc₂ h₂
  let u : Site (2*R+1) := (⟨p.1.val-1,by omega⟩,⟨p.2.val-1,by omega⟩)
  have hu : criticalTorusInner h u=p := by
    apply Prod.ext <;> apply Fin.ext
    · change R+1-R+(p.1.val-1)=p.1.val; omega
    · change R+1-R+(p.2.val-1)=p.2.val; omega
  refine ⟨(u,z.2),Prod.ext ?_ rfl⟩
  change criticalSiteTranslate o (criticalTorusInner h u)=z.1
  rw [hu,hp]

def orderedCenteredSup_radialChart {R L : ℕ} [NeZero L] (h : 2*R+3≤L) (M : ℕ)
    (q : FKTrotterVertex L M) :
    OrderedFKRadialChart (FKTrotterVertex (2*R+1) M) (FKTrotterVertex L M)
      (FKTrotterEdge (2*R+1) M .free) (FKTrotterEdge L M .periodic)
      fkTrotterSrc fkTrotterDst fkTrotterSrc fkTrotterDst where
  vertex := orderedTorusCompareVertex h M (orderedTorusCenterOffset h q.1)
  edge := orderedTorusCompareEdge h M (orderedTorusCenterOffset h q.1)
  localRadius := orderedTrotterSupMetric .free (criticalBoxCenter R,q.2)
  globalRadius := orderedTrotterSupMetric .periodic q
  radius_eq := orderedTorusCenterChart_metric_at_center h M q
  incidence := orderedTorusCompare_incidence h M _
  induced := fun e hs hd=>(orderedTorusCompareEdge_range h M _ e).mpr ⟨hs,hd⟩

theorem orderedCenteredSup_radialArm_eq {R L j : ℕ} [NeZero L] (h : 2*R+3≤L) (hj : j≤R)
    (M : ℕ) (q : FKTrotterVertex L M) (w : FKTrotterEdge L M .periodic→Bool) :
    let C := orderedCenteredSup_radialChart h M q
    orderedFKRadialArm fkTrotterSrc fkTrotterDst C.localRadius (w∘C.edge) (criticalBoxCenter R,q.2) j↔
      orderedFKRadialArm fkTrotterSrc fkTrotterDst C.globalRadius w q j := by
  intro C
  have he : C.vertex (criticalBoxCenter R,q.2)=q := by
    apply Prod.ext
    · exact disorderedCenteredTorusChart_center h q.1
    · rfl
  have hArm := orderedFKChart_radialArm_iff fkTrotterSrc fkTrotterDst fkTrotterSrc fkTrotterDst C w j
      (fun z hz=>orderedCenteredSup_chart_covers h M q z (hz.trans hj)) (criticalBoxCenter R,q.2)
  rwa [he] at hArm

end TFIMCKG
