module
public import TFIMCKG.OrderedSparseTiltCanonical

/-! Fixed-box raw tilt normalizers require no thermodynamic input.
The extra ghost time scalar cancels in the ratio of the two physical
pinned partition functions at the same mesh and transverse field. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical BigOperators Topology
set_option maxHeartbeats 700000

variable {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]

def orderedGhostSpinPartition {E V : Type*} [Fintype E] [Fintype V]
    (s d : E→V) (J : E→ℝ) (z : V) : ℝ :=
  ∑ σ : V→Bool, if σ z then fkSpinWeight s d J σ else 0

theorem orderedGhostPinnedSpinAverage_tilt_partition
    (s d : E→V) (J D : E→ℝ) (z : V) :
    orderedGhostPinnedSpinAverage s d J z (orderedSpinFieldTilt s d D) =
      orderedGhostSpinPartition s d (J+D) z / orderedGhostSpinPartition s d J z := by
  unfold orderedGhostPinnedSpinAverage orderedGhostSpinPartition
  apply congrArg₂ (· / ·) _ rfl
  apply Finset.sum_congr rfl
  intro σ _
  rw [orderedSpinWeight_add]
  split <;> ring

private theorem orderedGhost_sum_pin_subtype {X : Type*} [Fintype X] (P : X→Prop) (F : X→ℝ) :
    (∑ x : X, if P x then F x else 0) = ∑ x : {x // P x}, F x.1 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter P) (fun x => by simp) F

theorem orderedGhostSpinPartition_mesh_scalar
    (M : ℕ) (s d : E→V) (h : H→V) (J : E→ℝ) (B : H→ℝ) (g : ℝ) :
    fkPinnedSpinPartition (graphFKSrc (ghostFieldGraphSrc s h))
      (graphFKDst (ghostFieldGraphDst d)) (graphPinColumns M ∅)
      (graphPinColumns M (extraGraphGhostSet V)) (graphFKCoupling M (Sum.elim J B) g) true =
      Real.exp (((M:ℝ)+1)*trotterTemporalIsing (g/((M:ℝ)+1))) *
        orderedGhostSpinPartition (ghostTrotterSrc s h) (ghostTrotterDst d)
          (ghostTrotterStrength M J g B) (.inr ()) := by
  letI : DecidableEq (GhostTrotterVertex V M) := fun a b => Classical.propDecidable (a=b)
  letI : DecidableEq (GraphFKVertex (V⊕Unit) M) := fun a b => Classical.propDecidable (a=b)
  let src := graphFKSrc (M:=M) (ghostFieldGraphSrc s h)
  let dst := graphFKDst (M:=M) (ghostFieldGraphDst (H:=H) d)
  let Q := graphFKCoupling (V:=V⊕Unit) M (Sum.elim J B) g
  let F (σ : GhostTrotterVertex V M→Bool) := fkSpinWeight (ghostTrotterSrc s h)
    (ghostTrotterDst d) (ghostTrotterStrength M J g B) σ
  let C := Real.exp (((M:ℝ)+1)*trotterTemporalIsing (g/((M:ℝ)+1)))
  unfold fkPinnedSpinPartition orderedGhostSpinPartition
  change (∑ r : GraphFKVertex (V⊕Unit) M→Bool,
    if fkPins (graphPinColumns M ∅) (graphPinColumns M (extraGraphGhostSet V)) true r
    then fkSpinWeight src dst Q r else 0) = C * (∑ σ, if σ (.inr ())=true then F σ else 0)
  let S := fun σ : GhostTrotterVertex V M→Bool => σ (.inr ()) = true
  have hD : (∑ σ, if σ (.inr ())=true then F σ else 0) =
      ∑ σ : permanentGhostPlus V M, F σ.1 := by
    have h := orderedGhost_sum_pin_subtype S F
    convert h using 1
    · apply Finset.sum_congr (by ext a; simp)
      intro a _
      by_cases ha : S a <;> simp_all [S]
    · exact Finset.sum_congr (by ext a; simp) (fun a _ => rfl)
  rw [orderedGhost_sum_pin_subtype,hD,Finset.mul_sum]
  symm
  have h := Fintype.sum_equiv (permanentGhostPlusEquiv V M)
    (fun a => C * F a.1) (fun b => fkSpinWeight src dst Q b.1)
    (fun a => (ghost_pinnedMesh_extra_scalar M s d h J B g a.1).symm)
  convert h using 1
  exact Finset.sum_congr (by ext a; simp) (fun a _ => rfl)

def orderedGhostPinnedQuantumPartition (s d : E→V) (h : H→V) (J : E→ℝ) (B : H→ℝ)
    (g : ℝ) : ℝ :=
  graphPinnedPartition (ghostFieldGraphSrc s h) (ghostFieldGraphDst d)
    (Sum.elim J B) g ∅ (extraGraphGhostSet V) true

theorem orderedGhostPinnedQuantumPartition_pos (s d : E→V) (h : H→V) (J : E→ℝ)
    (B : H→ℝ) (g : ℝ) : 0<orderedGhostPinnedQuantumPartition s d h J B g :=
  graphPinnedPartition_pos (ghostFieldGraphSrc s h) (ghostFieldGraphDst d)
    (Sum.elim J B) g ∅ (extraGraphGhostSet V) (by simp) true

theorem orderedGhostSpinPartitionRatio_tendsto
    (s d : E→V) (h : H→V) (J : E→ℝ) (B B' : H→ℝ) (g : ℝ) (hg : 0<g) :
    Tendsto (fun M => orderedGhostSpinPartition (ghostTrotterSrc s h) (ghostTrotterDst d)
      (ghostTrotterStrength M J g B') (.inr ()) /
      orderedGhostSpinPartition (ghostTrotterSrc s h) (ghostTrotterDst d)
        (ghostTrotterStrength M J g B) (.inr ())) atTop
      (𝓝 (orderedGhostPinnedQuantumPartition s d h J B' g /
        orderedGhostPinnedQuantumPartition s d h J B g)) := by
  have hd : Disjoint (∅ : Finset (V⊕Unit)) (extraGraphGhostSet V) := by simp
  have hA (L : H→ℝ) := graphPinnedSpinPartition_tendsto (ghostFieldGraphSrc s h)
    (ghostFieldGraphDst d) (Sum.elim J L) g hg ∅ (extraGraphGhostSet V) hd true
  have hPos := orderedGhostPinnedQuantumPartition_pos s d h J B g
  have hh := (hA B').div (hA B) hPos.ne'
  apply hh.congr
  intro M
  simp only [Pi.div_apply]
  rw [orderedGhostSpinPartition_mesh_scalar M s d h J B' g,
    orderedGhostSpinPartition_mesh_scalar M s d h J B g,← mul_assoc,← mul_assoc]
  exact mul_div_mul_left _ _ (mul_pos (pow_pos (graphTransferConstant_pos (V⊕Unit) M g) _)
    (Real.exp_pos _)).ne'

end TFIMCKG
