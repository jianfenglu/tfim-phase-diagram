module

public import TFIMCKG.Unconditional.Correspondence.ReferenceLaw
import TFIMCKG.OrderedWorldlineTaggedEquivariance

/-! Finite products of the one-site reference. On the strict readout the
existing left-rational decoder recovers every real time pointwise, including
jump times. We apply the rational splitting law before taking site products. -/

@[expose] public noncomputable section
namespace TFIMCKG

open MeasureTheory
open scoped NNReal

namespace RodReference

private def siteEvent {V : Type} [DecidableEq V]
    (s : V → Set (OrderedUnitWorldlineTime → Bool)) : Set (OrderedPoissonWorldlineSample V) :=
  {w | ∀ x, (fun t : OrderedUnitWorldlineTime => orderedPoissonWorldlinePath w x t.val) ∈ s x}

section Split

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Nonempty A] [Nonempty B] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B]

omit [Nonempty A] in
private theorem siteEvent_measurable {s : A → Set (OrderedUnitWorldlineTime → Bool)}
    (hs : ∀ i, MeasurableSet (s i)) : MeasurableSet (siteEvent s) := by
  simp only [siteEvent, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact (Measurable.of_eval (fun t : OrderedUnitWorldlineTime =>
    orderedPoissonWorldlinePath_measurable i t.val)) (hs i)

private theorem siteEvent_relabel (g : ℝ≥0) (e : A ≃ B)
    (s : B → Set (OrderedUnitWorldlineTime → Bool)) (hs : ∀ i, MeasurableSet (s i)) :
    orderedUniformPoissonWorldline B g (siteEvent s) =
      orderedUniformPoissonWorldline A g (siteEvent (s ∘ e)) := by
  rw [← orderedUniformPoissonWorldline_relabel e g,
    Measure.map_apply (orderedWorldlineSampleRelabel_measurable e) (siteEvent_measurable hs)]
  congr 1
  ext w
  simp only [Set.mem_preimage, siteEvent, Set.mem_ofPred_eq]
  exact (e.forall_congr_right).symm.trans (by simp only [orderedWorldlineRelabel_path,
    Function.comp_apply])

variable [MeasurableSingletonClass (A ⊕ B)]

private theorem siteEvent_split (g : ℝ≥0)
    (s : (A ⊕ B) → Set (OrderedUnitWorldlineTime → Bool)) (hs : ∀ i, MeasurableSet (s i)) :
    orderedUniformPoissonWorldline (A ⊕ B) g (siteEvent s) =
      orderedUniformPoissonWorldline A g (siteEvent (s ∘ Sum.inl)) *
      orderedUniformPoissonWorldline B g (siteEvent (s ∘ Sum.inr)) := by
  let D := {X : OrderedRationalRodArray (A ⊕ B) | ∀ x, orderedWorldlineDecode X x ∈ s x}
  have hD : MeasurableSet D := by
    simp only [D, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact (Measurable.of_eval (orderedWorldlineDecode_measurable i)) (hs i)
  let P := fun w : OrderedPoissonWorldlineSample (A ⊕ B) =>
    orderedWorldlineRationalRead (orderedPoissonWorldlinePath w)
  let Q := fun w : OrderedPoissonWorldlineSample A × OrderedPoissonWorldlineSample B =>
    orderedWorldlineRationalRead (orderedWorldlineSeparatedPath w)
  have hp : Measurable P := Measurable.of_eval (fun i =>
    orderedPoissonWorldlinePath_measurable i.1 (i.2.val : ℝ))
  have hq : Measurable Q := by
    apply Measurable.of_eval
    rintro ⟨x|y,t⟩
    · exact (orderedPoissonWorldlinePath_measurable x (t.val : ℝ)).comp measurable_fst
    · exact (orderedPoissonWorldlinePath_measurable y (t.val : ℝ)).comp measurable_snd
  have hP : P ⁻¹' D = siteEvent s := by
    ext w
    have h (x : A ⊕ B) : orderedWorldlineDecode (P w) x =
        (fun t : OrderedUnitWorldlineTime => orderedPoissonWorldlinePath w x t.val) :=
      funext (orderedWorldlineDecode_read _ _ (orderedPoissonWorldline_leftRegular w x))
    simp only [Set.mem_preimage, D, Set.mem_ofPred_eq, h, siteEvent]
  have hQ : Q ⁻¹' D = siteEvent (s ∘ Sum.inl) ×ˢ siteEvent (s ∘ Sum.inr) := by
    ext w
    have h (x : A ⊕ B) : orderedWorldlineDecode (Q w) x =
        (fun t : OrderedUnitWorldlineTime => orderedWorldlineSeparatedPath w x t.val) := by
      apply funext
      apply orderedWorldlineDecode_read
      cases x with
      | inl a => exact orderedPoissonWorldline_leftRegular w.1 a
      | inr b => exact orderedPoissonWorldline_leftRegular w.2 b
    simp only [Set.mem_preimage, D, Set.mem_ofPred_eq, h, Set.mem_prod, siteEvent, Sum.forall,
      orderedWorldlineSeparatedPath, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  let _ := rodReference_isProbability B g
  have he := congrArg (fun μ : Measure (OrderedRationalRodArray (A ⊕ B)) => μ D)
    (orderedUniformPoissonRationalProductLaw (A := A) (B := B) g)
  change (orderedUniformPoissonWorldline (A ⊕ B) g).map P D =
    ((orderedUniformPoissonWorldline A g).prod (orderedUniformPoissonWorldline B g)).map Q D at he
  rw [Measure.map_apply hp hD, Measure.map_apply hq hD, hP, hQ, Measure.prod_prod] at he
  exact he

end Split

private theorem siteEvent_unit (g : ℝ≥0) (s : Unit → Set (OrderedUnitWorldlineTime → Bool))
    (hs : ∀ i, MeasurableSet (s i)) :
    orderedUniformPoissonWorldline Unit g (siteEvent s) = ∏ i, rodBareLaw g (s i) := by
  have hm : Measurable (fun (w : OrderedPoissonWorldlineSample Unit)
      (t : OrderedUnitWorldlineTime) => orderedPoissonWorldlinePath w () t.val) :=
    Measurable.of_eval (fun t => orderedPoissonWorldlinePath_measurable () t.val)
  rw [Fintype.prod_unique, rodBareLaw_eq_strict, Measure.map_apply hm (hs _)]
  congr 1
  ext w
  exact ⟨fun h => h (), fun h x => by cases x; exact h⟩

private theorem siteEvent_pi (g : ℝ≥0) (n : ℕ) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace V]
      [MeasurableSingletonClass V], Fintype.card V = n+1 →
      ∀ s : V → Set (OrderedUnitWorldlineTime → Bool), (∀ i, MeasurableSet (s i)) →
        orderedUniformPoissonWorldline V g (siteEvent s) = ∏ i, rodBareLaw g (s i) := by
  induction n with
  | zero =>
    intro V _ _ _ _ _ hc s hs
    let e : Unit ≃ V := Fintype.equivOfCardEq (by simp [hc])
    rw [siteEvent_relabel g e s hs, siteEvent_unit g (s ∘ e) (fun x => hs (e x))]
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  | succ n ih =>
    intro V _ _ _ _ _ hc s hs
    let _ : MeasurableSingletonClass (Unit ⊕ Fin (n+1)) := by
      constructor
      rintro (a|b)
      · simpa only [Set.image_singleton] using (measurableSet_singleton a).inl_image
      · simpa only [Set.image_singleton] using (measurableSet_singleton b).inr_image
    let e : Unit ⊕ Fin (n+1) ≃ V :=
      Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, hc]; omega)
    rw [siteEvent_relabel g e s hs, siteEvent_split g (s ∘ e) (fun i => hs (e i)),
      siteEvent_unit g ((s ∘ e) ∘ Sum.inl) (fun i => hs (e (Sum.inl i))),
      ih _ (Fintype.card_fin _) ((s ∘ e) ∘ Sum.inr) (fun i => hs (e (Sum.inr i)))]
    exact (Fintype.prod_sum_type (fun i => rodBareLaw g (s (e i)))).symm.trans
      (Fintype.prod_equiv e _ _ (fun _ => rfl))

end RodReference

open RodReference

/-- The reference law with the trajectory at each site grouped as one coordinate.
The paths are read with the inclusive convention at every time. -/
theorem rodReference_map_curry (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (g : ℝ≥0) :
    ((orderedUniformPoissonWorldline V g).map (orderedWorldlineRealRead ∘ rodRightPath)).map
      (MeasurableEquiv.curry V OrderedUnitWorldlineTime Bool) =
      Measure.pi (fun _ : V => rodBareLaw g) := by
  rw [rodReference_map_rightRead]
  symm
  apply Measure.pi_eq
  intro s hs
  let e := MeasurableEquiv.curry V OrderedUnitWorldlineTime Bool
  rw [Measure.map_map e.measurable rodReferenceRead_measurable,
    Measure.map_apply (e.measurable.comp rodReferenceRead_measurable) (MeasurableSet.univ_pi hs)]
  have hp : Fintype.card V = Fintype.card V - 1 + 1 :=
    (Nat.sub_add_cancel Fintype.card_pos).symm
  have h : (e ∘ orderedWorldlineRealRead ∘ orderedPoissonWorldlinePath) ⁻¹' Set.univ.pi s =
      siteEvent s := by
    ext w
    exact Set.mem_univ_pi
  rw [h]
  exact siteEvent_pi g _ V hp s hs

end TFIMCKG
