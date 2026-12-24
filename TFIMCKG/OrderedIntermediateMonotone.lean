module
public import TFIMCKG.FKCouplingMonotonicity
public import TFIMCKG.OrderedAnnulusUniformCollar
public import TFIMCKG.OrderedDyadicOutgoingFace

/-! Increasing-success transfer at fixed Trotter mesh and fixed field.
Only outgoing arms, joining connections, and face success are monotone. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval

variable {E V : Type*} [Fintype E] [Fintype V]

theorem orderedGraphCoupling_const_le (M : ℕ) {v K g : ℝ} (hvK : v≤K)
    (e : GraphFKEdge V E M) :
    graphFKCoupling M (fun _ => v) g e ≤ graphFKCoupling M (fun _ => K) g e := by
  rcases e with p|p
  · exact div_le_div_of_nonneg_right hvK (by positivity)
  · exact le_rfl

theorem orderedFreeSuccess_coupling_mono (s d : E → V) (J J' : E → ℝ)
    (hJ : ∀ e,0≤J e) (hLe : ∀ e,J e≤J' e)
    (P : (E → Bool) → Prop) (hP : ∀ ⦃w q⦄,w≤q → P w → P q) :
    orderedFKWeightedEvent (fkFreeBondMarginal s d J) P ≤
      orderedFKWeightedEvent (fkFreeBondMarginal s d J') P := by
  rw [orderedFKWeightedEvent_eq_average,orderedFKWeightedEvent_eq_average]
  apply fkFreeAverage_coupling_mono s d J J' hJ hLe
  · intro w
    split <;> norm_num
  · intro w q hwq
    by_cases hw : P w
    · simp [hw,hP hwq hw]
    · simp only [hw,if_false]
      split <;> norm_num

theorem orderedFreeFailure_coupling_antitone (s d : E → V) (J J' : E → ℝ)
    (hJ : ∀ e,0≤J e) (hLe : ∀ e,J e≤J' e)
    (P : (E → Bool) → Prop) (hP : ∀ ⦃w q⦄,w≤q → P w → P q) :
    fkFreeAverage s d J' (fun w => if ¬ P w then 1 else 0) ≤
      fkFreeAverage s d J (fun w => if ¬ P w then 1 else 0) := by
  have hBad (L : E → ℝ) (hL : ∀ e,0≤L e) :
      fkFreeAverage s d L (fun w => if ¬P w then 1 else 0) =
        1-orderedFKWeightedEvent (fkFreeBondMarginal s d L) P := by
    have hZ : (∑ w, fkFreeBondMarginal s d L w) ≠ 0 :=
      (fkFreePartition_pos s d L hL).ne'
    rw [← orderedFKWeightedEvent_complement _ hZ P]
    refine Eq.trans ?_ (orderedFKWeightedEvent_eq_average s d L (fun w => ¬P w)).symm
    apply congrArg (fkFreeAverage s d L)
    funext w
    by_cases h : ¬P w <;> simp [h]
  calc
    _ = 1-orderedFKWeightedEvent (fkFreeBondMarginal s d J') P :=
      hBad J' (fun e => (hJ e).trans (hLe e))
    _ ≤ 1-orderedFKWeightedEvent (fkFreeBondMarginal s d J) P :=
      sub_le_sub_left (orderedFreeSuccess_coupling_mono s d J J' hJ hLe P hP) 1
    _ = _ := (hBad J hJ).symm

theorem orderedMeshFaceArmFailure_of_lower_coupling (s d : E → V) (A B : V → Prop)
    (M : ℕ) {v K g : ℝ} (hv : 0≤v) (hvK : v≤K) (hg : 0<g) :
    orderedMeshFaceArmFailure s d (fun _ => K) g A B M ≤
      orderedMeshFaceArmFailure s d (fun _ => v) g A B M := by
  unfold orderedMeshFaceArmFailure
  exact orderedFreeFailure_coupling_antitone _ _ _ _
    (graphFKCoupling_nonneg M _ _ hg (fun _ => hv)) (orderedGraphCoupling_const_le M hvK) _
    (fun _ _ h hP => orderedMeshFaceArmAsCross_mono s d A B h hP)

theorem orderedAnnulusMeshSeamRate_of_lower_coupling (s d : E → V) (x y : V)
    (M : ℕ) {v K g : ℝ} (hv : 0≤v) (hvK : v≤K) (hg : 0<g) :
    orderedAnnulusMeshSeamRate s d (fun _=>v) g x y M ≤
      orderedAnnulusMeshSeamRate s d (fun _=>K) g x y M := by
  unfold orderedAnnulusMeshSeamRate
  exact orderedFreeSuccess_coupling_mono _ _ _ _
    (graphFKCoupling_nonneg M _ _ hg (fun _ => hv)) (orderedGraphCoupling_const_le M hvK) _
    (fun _ _ h hP => fkIntrinsicConnected_mono h hP)

theorem orderedAnnulusFourFaces_bad_of_lower_coupling (B M n j a : ℕ) (hB : j≤B)
    {v K g : ℝ} (hv : 0≤v) (hvK : v≤K) (hg : 0<g) :
    orderedAnnulusSquareAverage B M K g
      (fun w => if ¬orderedAnnulusFourFaceGood B n j M a hB w then 1 else 0) ≤
    orderedAnnulusSquareAverage B M v g
      (fun w => if ¬orderedAnnulusFourFaceGood B n j M a hB w then 1 else 0) := by
  unfold orderedAnnulusSquareAverage
  refine orderedFreeFailure_coupling_antitone _ _ _ _
    (graphFKCoupling_nonneg M _ _ hg (fun _ => hv)) (orderedGraphCoupling_const_le M hvK) _ ?_
  intro w q hwq hw
  by_contra hq
  have h := orderedAnnulusFourFaces_bad_antitone B M n j a hB hwq
  norm_num [hw,hq] at h

theorem orderedAnnulusReferenceFromFaces.of_lower_coupling {v K g ζ : ℝ}
    (ref : OrderedAnnulusReferenceFromFaces v g ζ) (hv : 0≤v) (hvK : v≤K) (hg : 0<g) :
    Nonempty (OrderedAnnulusReferenceFromFaces K g ζ) := by
  refine ⟨⟨ref.n,ref.h,ref.step,ref.pad,ref.width,ref.depth,ref.x₁,ref.x₂,ref.y,ref.r,
    ref.step_pos,ref.width_pos,ref.depth_pos,ref.depth_fit,ref.horizontal,ref.left_fit,
    ref.right_fit,ref.rate,?_⟩⟩
  filter_upwards [ref.eventually_mesh] with M hM
  exact hM.trans (orderedAnnulusMeshSeamRate_of_lower_coupling orderedRectBondSrc
    orderedRectBondDst (ref.x₁,ref.y) (ref.x₂,ref.y) M hv hvK hg)

end TFIMCKG
