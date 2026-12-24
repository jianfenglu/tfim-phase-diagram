module
public import TFIMCKG.OrderedFKOpenBoxMesh
public import TFIMCKG.OrderedFKChartRadialTests
public import TFIMCKG.OrderedFKUnorderedChartPaths

/-! Exact open spatial sup-ball range for an inset center. No range
identification is made for a collar that meets the open boundary. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

structure OrderedOpenCenterFits {L : ℕ} (x : Site L) (R : ℕ) : Prop where
  left : R≤x.1.val
  bottom : R≤x.2.val
  right : x.1.val+R<L
  top : x.2.val+R<L

theorem OrderedOpenCenterFits.fitX {L : ℕ} {x : Site L} {R : ℕ} (h : OrderedOpenCenterFits x R) :
    x.1.val-R+(2*R+1)≤L := by have := h.left; have := h.right; omega

theorem OrderedOpenCenterFits.fitY {L : ℕ} {x : Site L} {R : ℕ} (h : OrderedOpenCenterFits x R) :
    x.2.val-R+(2*R+1)≤L := by have := h.bottom; have := h.top; omega

abbrev orderedOpenCenterVertex {R L : ℕ} {x : Site L} (h : OrderedOpenCenterFits x R) (M : ℕ) :=
  orderedOpenBoxVertex (x.1.val-R) (x.2.val-R) h.fitX h.fitY M

abbrev orderedOpenCenterEdge {R L : ℕ} {x : Site L} (h : OrderedOpenCenterFits x R) (M : ℕ) :=
  orderedOpenBoxEdge (x.1.val-R) (x.2.val-R) h.fitX h.fitY M

abbrev orderedOpenCenterSlice {R L : ℕ} {x : Site L} (h : OrderedOpenCenterFits x R) (M : ℕ) (K g : ℝ) :=
  orderedOpenBox_registeredSlice (x.1.val-R) (x.2.val-R) h.fitX h.fitY M K g

theorem orderedOpenCenter_chart_center {R L : ℕ} {x : Site L} (h : OrderedOpenCenterFits x R)
    (M : ℕ) (t : Fin (M+1)) :
    orderedOpenCenterVertex h M (criticalBoxCenter R,t)=(x,t) := by
  apply Prod.ext
  · apply Prod.ext <;> apply Fin.ext
    · change x.1.val-R+R=x.1.val
      exact Nat.sub_add_cancel h.left
    · change x.2.val-R+R=x.2.val
      exact Nat.sub_add_cancel h.bottom
  · rfl

theorem orderedOpenCenter_chart_range {R L : ℕ} {x : Site L} (h : OrderedOpenCenterFits x R)
    (M : ℕ) (t : Fin (M+1)) (z : FKTrotterVertex L M) :
    z∈Set.range (orderedOpenCenterVertex h M)↔orderedTrotterSupMetric .free (x,t) z≤R := by
  rw [orderedOpenBoxVertex_range,orderedOpenBoxSite_range]
  change (x.1.val-R≤z.1.1.val ∧ z.1.1.val<x.1.val-R+(2*R+1) ∧
    x.2.val-R≤z.1.2.val ∧ z.1.2.val<x.2.val-R+(2*R+1))↔
      max (Nat.dist x.1.val z.1.1.val) (Nat.dist x.2.val z.1.2.val)≤R
  have hx := h.left
  have hy := h.bottom
  rw [max_le_iff]
  unfold Nat.dist
  omega

theorem orderedOpenCenter_chart_metric {R L : ℕ} {x : Site L} (h : OrderedOpenCenterFits x R)
    (M : ℕ) (t : Fin (M+1)) (z : FKTrotterVertex (2*R+1) M) :
    orderedTrotterSupMetric .free (x,t) (orderedOpenCenterVertex h M z)=
      orderedTrotterSupMetric .free (criticalBoxCenter R,t) z := by
  change max (Nat.dist x.1.val (x.1.val-R+z.1.1.val)) (Nat.dist x.2.val (x.2.val-R+z.1.2.val))=
    max (Nat.dist R z.1.1.val) (Nat.dist R z.1.2.val)
  have hx := (Nat.dist_add_add_left (x.1.val-R) R z.1.1.val)
  have hy := (Nat.dist_add_add_left (x.2.val-R) R z.1.2.val)
  rw [Nat.sub_add_cancel h.left] at hx
  rw [Nat.sub_add_cancel h.bottom] at hy
  rw [hx,hy]

def orderedOpenCenter_radialChart {R L : ℕ} {x : Site L} (h : OrderedOpenCenterFits x R)
    (M : ℕ) (t : Fin (M+1)) :
    OrderedFKRadialChart (FKTrotterVertex (2*R+1) M) (FKTrotterVertex L M)
      (FKTrotterEdge (2*R+1) M .free) (FKTrotterEdge L M .free)
      fkTrotterSrc fkTrotterDst fkTrotterSrc fkTrotterDst where
  vertex := orderedOpenCenterVertex h M
  edge := orderedOpenCenterEdge h M
  localRadius := orderedTrotterSupMetric .free (criticalBoxCenter R,t)
  globalRadius := orderedTrotterSupMetric .free (x,t)
  radius_eq := orderedOpenCenter_chart_metric h M t
  incidence := orderedOpenBoxMesh_incidence _ _ h.fitX h.fitY M
  induced := fun e hs hd=>(orderedOpenBoxMesh_range _ _ h.fitX h.fitY M e).mpr ⟨hs,hd⟩

theorem orderedOpenCenter_radialArm_iff {R L n : ℕ} {x : Site L} (h : OrderedOpenCenterFits x R)
    (hn : n≤R) (M : ℕ) (t : Fin (M+1)) (w : FKTrotterEdge L M .free→Bool) :
    let C := orderedOpenCenter_radialChart h M t
    orderedFKRadialArm fkTrotterSrc fkTrotterDst C.localRadius (w∘C.edge) (criticalBoxCenter R,t) n↔
    orderedFKRadialArm fkTrotterSrc fkTrotterDst C.globalRadius w (x,t) n := by
  intro C
  have he : C.vertex (criticalBoxCenter R,t)=(x,t) := orderedOpenCenter_chart_center h M t
  have hA := orderedFKChart_radialArm_iff fkTrotterSrc fkTrotterDst fkTrotterSrc fkTrotterDst C w n
    (fun z hz=>(orderedOpenCenter_chart_range h M t z).mpr (hz.trans hn)) (criticalBoxCenter R,t)
  rwa [he] at hA

theorem orderedOpenCenter_intrinsic_local {R L : ℕ} {x : Site L} (h : OrderedOpenCenterFits x R)
    (M : ℕ) (w : FKTrotterEdge L M .free→Bool)
    (u v : FKTrotterVertex (2*R+1) M) :
    let e := orderedOpenCenterEdge h M
    let f := orderedOpenCenterVertex h M
    fkIntrinsicConnected fkTrotterSrc fkTrotterDst (w∘e) u v ↔
      fkIntrinsicConnected fkTrotterSrc fkTrotterDst
        (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈Set.range f) w) (f u) (f v) := by
  intro e f
  apply orderedIntrinsicConnected_embedding_unordered f e fkTrotterSrc fkTrotterDst
    fkTrotterSrc fkTrotterDst _ _ (orderedOpenBoxMesh_incidence _ _ h.fitX h.fitY M) _ _ u v
  · intro p
    have hf := (orderedOpenBoxMesh_range _ _ h.fitX h.fitY M (e p)).mp ⟨p,rfl⟩
    simp [orderedAnnulusRegionMask,Function.comp_def]
    exact fun _=>by simpa using hf
  · intro p hp _
    have hf : fkTrotterSrc p∈Set.range f ∧ fkTrotterDst p∈Set.range f := by
      simp only [orderedAnnulusRegionMask,Bool.and_eq_true,decide_eq_true_eq] at hp
      exact hp.2
    exact (orderedOpenBoxMesh_range _ _ h.fitX h.fitY M p).mpr hf

theorem orderedOpenCenter_radialTwoArm_iff {R L n : ℕ} {x : Site L} (h : OrderedOpenCenterFits x R)
    (hn : n≤R) (M : ℕ) (t : Fin (M+1)) (w : FKTrotterEdge L M .free→Bool) :
    let C := orderedOpenCenter_radialChart h M t
    orderedFKRadialTwoArmFailure fkTrotterSrc fkTrotterDst C.localRadius (w∘C.edge) n↔
    orderedFKRadialTwoArmFailure fkTrotterSrc fkTrotterDst C.globalRadius
      (orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (fun z=>C.globalRadius z≤R) w) n := by
  intro C
  have hR : (fun z=>z∈Set.range C.vertex)=(fun z=>C.globalRadius z≤R) := by
    funext z
    exact propext (orderedOpenCenter_chart_range h M t z)
  have hA := orderedFKChart_radialTwoArmFailure_iff fkTrotterSrc fkTrotterDst fkTrotterSrc fkTrotterDst C w n
    (fun z hz=>(orderedOpenCenter_chart_range h M t z).mpr (hz.trans hn))
    (orderedOpenCenter_intrinsic_local h M w)
  rwa [hR] at hA

end TFIMCKG
