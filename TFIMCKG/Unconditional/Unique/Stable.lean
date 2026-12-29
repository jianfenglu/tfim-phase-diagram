module

public import TFIMCKG.OrderedFKWiredMeshMarkBounds
public import TFIMCKG.OrderedFKAmbientHaloNativePair
public import TFIMCKG.OrderedFKAmbientFullBoxRegistration
public import TFIMCKG.OrderedFKHaloShellAmbientTrace

/-!
# Stable finite-volume readouts

The free and boundary-collapsed graphs have the same mesh links. For
both graphs we use the existing finite-volume Poisson convergence with
a bounded indicator stable on the physical mark samples.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Unique
open MeasureTheory Filter
open scoped Classical Topology NNReal

attribute [local instance] orderedFKCenteredTag_measurableSpace

abbrev Edges (R M : ℕ) :=
  GraphFKEdge (Site (2*R+1)) (OrderedRectBond (2*R) (2*R)) M

abbrev Nodes (R M : ℕ) := GraphFKVertex (Site (2*R+1)) M

abbrev Base (R : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :=
  graphPoissonPhysicalLaw (V := Site (2*R+1))
    (fun _ : OrderedRectBond (2*R) (2*R) => K) (fun _ => hK) g hg.le

def MeshLimit (R : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (ν : Measure OrderedFKAmbientDyadicCode) {T : ℕ → Type} [∀ M, Fintype (T M)]
    (π : ∀ M, Nodes R M → T M) : Prop :=
  ∀ (A : Set OrderedFKAmbientDyadicCode) (P : ∀ M, (Edges R M → Bool) → Prop),
    MeasurableSet A →
    (∀ᵐ w ∂Base R K g hK hg, ∀ᶠ M : ℕ in atTop,
      P M (graphPoissonSampleOpen w.2 M) ↔ orderedFKAmbientDyadicReadout R w ∈ A) →
    Tendsto (fun M => fkFreeAverage (π M ∘ graphFKSrc orderedRectBondSrc)
      (π M ∘ graphFKDst orderedRectBondDst) (graphFKCoupling M (fun _ => K) g)
      (fun ω => if P M ω then 1 else 0)) atTop (𝓝 (ν.real A))

private theorem map_event (R : ℕ) (A : Set OrderedFKAmbientDyadicCode) (hA : MeasurableSet A)
    (μ : Measure (PoissonIIDMarks ((OrderedRectBond (2*R) (2*R) ⊕ Site (2*R+1)) × ℝ))) :
    (μ.map (orderedFKAmbientDyadicReadout R)).real A =
      ∫ w, (if orderedFKAmbientDyadicReadout R w ∈ A then (1:ℝ) else 0) ∂μ := by
  have hI : Measurable (A.indicator (1 : OrderedFKAmbientDyadicCode → ℝ)) :=
    measurable_const.indicator hA
  rw [← integral_indicator_one hA,
    integral_map (orderedFKAmbientDyadicReadout_measurable R).aemeasurable hI.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun w => by simp [Set.indicator])

theorem free_limit (R : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    MeshLimit R K g hK hg (orderedFKAmbientFreeDyadicLaw R K hK g hg)
      (T := Nodes R) (fun _ => id) := by
  let _ := orderedFKCenteredTag_measurableSingleton R
  intro A P hA h
  let J := fun _ : OrderedRectBond (2*R) (2*R) => K
  let r := graphPoissonTotalIntensity (V := Site (2*R+1)) J (fun _ => hK) g hg.le
  let p := orderedGraphPhysicalTagMass (V := Site (2*R+1)) J (fun _ => hK) g hg
  have hp := orderedGraphPhysicalTagMass_sum (V := Site (2*R+1)) J (fun _ => hK) g hg
  rw [orderedFKAmbientFreeDyadicLaw, map_event R A hA,
    orderedPhysicalFKFreeMarkLaw_integral _ _ _ _ _ _ ∅ (by simp)]
  refine orderedFK_tendsto_stable_path orderedRectBondSrc orderedRectBondDst J
    (fun _ => hK) g hg r p hp ?_ ?_ _ _ ?_ ?_
  · intro i
    unfold r p
    rw [← NNReal.coe_mul, orderedGraphPhysicalTagMass_total_mul]
    rfl
  · intro x
    unfold r p
    rw [← NNReal.coe_mul, orderedGraphPhysicalTagMass_total_mul]
    rfl
  · intro M ω
    split <;> norm_num
  · filter_upwards [h] with w hw
    filter_upwards [hw] with M hM
    simp only [hM]


abbrev pins (r M : ℕ) : Set (Nodes (r+1) M) :=
  Prod.fst ⁻¹' orderedCenteredHaloPinned r (r+1)

abbrev collapse (r M : ℕ) := orderedWireCollapse (pins r M)

theorem wired_limit (r : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    MeshLimit (r+1) K g hK hg (orderedFKAmbientWiredShellDyadicLaw r K hK g hg)
      (T := fun M => OrderedWireQuotientVertex (pins r M)) (collapse r) := by
  let R := r+1
  let _ := orderedFKCenteredTag_measurableSingleton R
  intro A P hA h
  let J := fun _ : OrderedRectBond (2*R) (2*R) => K
  let rate := graphPoissonTotalIntensity (V := Site (2*R+1)) J (fun _ => hK) g hg.le
  let p := orderedGraphPhysicalTagMass (V := Site (2*R+1)) J (fun _ => hK) g hg
  have hp := orderedGraphPhysicalTagMass_sum (V := Site (2*R+1)) J (fun _ => hK) g hg
  rw [orderedFKAmbientWiredShellDyadicLaw, map_event R A hA,
    orderedPhysicalFKWiredMarkLaw_integral _ _ _ _ _ _ _ ∅ (by simp)]
  let F (M : ℕ) (ω : Edges R M → Bool) := if P M ω then (1:ℝ) else 0
  refine (orderedFKWired_tendsto_stable_path orderedRectBondSrc orderedRectBondDst J
    (fun _ => hK) g hg (orderedCenteredHaloPinned r R) rate p hp ?_ ?_ F _ ?_ ?_).congr ?_
  · intro i
    unfold rate p
    rw [← NNReal.coe_mul, orderedGraphPhysicalTagMass_total_mul]
    rfl
  · intro x
    unfold rate p
    rw [← NNReal.coe_mul, orderedGraphPhysicalTagMass_total_mul]
    rfl
  · intro M ω
    unfold F
    split <;> norm_num
  · filter_upwards [h] with w hw
    filter_upwards [hw] with M hM
    simp only [F, hM, R]
  · intro M
    have hP := orderedCenteredHaloPinned_nonempty (Nat.lt_succ_self r)
    have hq := orderedFKWiredMesh_countTilt_eq_quotientFree M orderedRectBondSrc
      orderedRectBondDst _ hP J g (F M)
    refine hq.trans ?_
    exact congrArg (fun t => @fkFreeAverage _ _ t _ (collapse r M ∘ graphFKSrc orderedRectBondSrc)
      (collapse r M ∘ graphFKDst orderedRectBondDst) (graphFKCoupling M J g) (F M))
      (Subsingleton.elim _ _)


theorem base_full (R : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    ∀ᵐ w ∂Base R K g hK hg, ∀ j : Fin w.1, (w.2 j).2 ∈ Set.Ico (0:ℝ) 1 := by
  let _ := orderedFKCenteredTag_measurableSingleton R
  let J := fun _ : OrderedRectBond (2*R) (2*R) => K
  let rate := graphPoissonTotalIntensity (V := Site (2*R+1)) J (fun _ => hK) g hg.le
  let p := orderedGraphPhysicalTagMass (V := Site (2*R+1)) J (fun _ => hK) g hg
  have hp := orderedGraphPhysicalTagMass_sum (V := Site (2*R+1)) J (fun _ => hK) g hg
  filter_upwards [markedPoissonCircle_ae_timeSupport rate p hp ∅] with w hw
  exact fun j => (hw j).1


end TFIMCKG.Unique
