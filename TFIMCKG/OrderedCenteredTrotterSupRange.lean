module
public import TFIMCKG.OrderedCenteredTrotterSupChart

/-! The periodic chart registers exactly the ambient spatial
sup-ball, including all imaginary times and the outer face. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedCenteredSup_chart_range {R L : ℕ} [NeZero L] (h : 2*R+3≤L)
    (M : ℕ) (q z : FKTrotterVertex L M) :
    z∈Set.range (orderedTorusCompareVertex h M (orderedTorusCenterOffset h q.1)) ↔
      orderedTrotterSupMetric .periodic q z≤R := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [orderedTorusCenterChart_metric_at_center h M q x]
    change max (Nat.dist R x.1.1.val) (Nat.dist R x.1.2.val)≤R
    have hx := x.1.1.isLt
    have hy := x.1.2.isLt
    unfold Nat.dist
    exact max_le (by omega) (by omega)
  · exact orderedCenteredSup_chart_covers h M q z

theorem orderedCenteredSup_radialTwoArm_iff {R L n : ℕ} [NeZero L] (h : 2*R+3≤L) (hn : n≤R)
    (M : ℕ) (q : FKTrotterVertex L M) (w : FKTrotterEdge L M .periodic→Bool) :
    let v := orderedTorusCompareVertex h M (orderedTorusCenterOffset h q.1)
    let e := orderedTorusCompareEdge h M (orderedTorusCenterOffset h q.1)
    let rad := orderedTrotterSupMetric .periodic q
    orderedFKRadialTwoArmFailure fkTrotterSrc fkTrotterDst
      (orderedTrotterSupMetric .free (criticalBoxCenter R,q.2)) (w∘e) n ↔
    orderedFKRadialTwoArmFailure fkTrotterSrc fkTrotterDst rad
      (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (fun x=>rad x≤R) w) n := by
  intro v e rad
  let C := orderedCenteredSup_radialChart h M q
  have hR : (fun x=>x∈Set.range v)=(fun x=>rad x≤R) := by
    funext x
    exact propext (orderedCenteredSup_chart_range h M q x)
  have h1 := orderedFKChart_radialTwoArmFailure_iff fkTrotterSrc fkTrotterDst fkTrotterSrc
    fkTrotterDst C w n (fun x hx=>orderedCenteredSup_chart_covers h M q x (hx.trans hn))
    (orderedTorusCompare_intrinsic_local h M (orderedTorusCenterOffset h q.1) w)
  change orderedFKRadialTwoArmFailure fkTrotterSrc fkTrotterDst
    (orderedTrotterSupMetric .free (criticalBoxCenter R,q.2)) (w∘e) n ↔
    orderedFKRadialTwoArmFailure fkTrotterSrc fkTrotterDst rad
      (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈Set.range v) w) n at h1
  rwa [hR] at h1

end TFIMCKG
