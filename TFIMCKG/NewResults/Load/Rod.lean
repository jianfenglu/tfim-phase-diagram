module

public import TFIMCKG.NewResults.Skeleton.Admissible
public import TFIMCKG.NewResults.Transfer.Cycle
public import TFIMCKG.OrderedFKFaceContacts

/-!
# Spatial edges at a rod visited by a charged shape

Appendix J.2.4, pp. 120–121, L4908–4914. A rod with no occupied
incident spatial bond can only support components confined to that
rod. Such components have zero transverse charge.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {w h : ℕ}

/-- The spatial bonds incident on a fixed rod at all mesh times. -/
def spatialIncident (M : ℕ) (x : CylinderVertex w h) :
    Finset (GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M) :=
  orderedMeshIncidentCells cylinderSrc cylinderDst M {x}

private theorem mem_spatialIncident {M : ℕ} {x : CylinderVertex w h}
    {e : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M} :
    e ∈ spatialIncident M x ↔ ∃ a : CylinderEdge w h,
      (cylinderSrc a = x ∨ cylinderDst a = x) ∧ ∃ t, Sum.inl (a,t) = e := by
  simp only [spatialIncident, orderedMeshIncidentCells, orderedMeshBridgeCells,
    Finset.mem_biUnion, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ,
    Finset.mem_map, true_and]
  rfl

/-- Each of the four directions contributes at most one bond per mesh time. -/
theorem card_spatialIncident_le (M : ℕ) (x : CylinderVertex w h) :
    (spatialIncident M x).card ≤ 4*(M+1) := by
  let A : Finset (CylinderEdge w h) := {.inl x, .inr x,
    .inl ((finRotate w).symm x.1,x.2), .inr (x.1,(finRotate h).symm x.2)}
  let I := A ×ˢ (Finset.univ : Finset (Fin (M+1)))
  have hA : A.card ≤ 4 := Finset.card_le_four
  have hi : spatialIncident M x ⊆ I.image Sum.inl := by
    intro e he
    obtain ⟨a,hx,t,rfl⟩ := mem_spatialIncident.mp he
    refine Finset.mem_image.mpr ⟨(a,t),Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,rfl⟩
    rcases a with ⟨u,v⟩ | ⟨u,v⟩ <;> rcases hx with hx | hx <;>
      subst x <;> simp [A,cylinderSrc,cylinderDst,-finRotate_apply,-finRotate_symm_apply]
  refine ((Finset.card_le_card hi).trans Finset.card_image_le).trans ?_
  rw [show I = A ×ˢ Finset.univ from rfl,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ hA

variable {M : ℕ}

/-- The coupling of every such spatial bond on the periodic mesh. -/
theorem graphFKCoupling_of_mem_spatialIncident (K g : ℝ) {x : CylinderVertex w h}
    {e : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M}
    (he : e ∈ spatialIncident M x) :
    graphFKCoupling M (cylinderCoupling K K K) g e = K / ((M+1:ℕ):ℝ) := by
  obtain ⟨a,_,t,rfl⟩ := mem_spatialIncident.mp he
  rcases a with ⟨u,v⟩ | ⟨u,v⟩ <;>
    simp only [graphFKCoupling, cylinderCoupling, axialCoupling, ite_self]

/-- The shape occupies a vertex of the rod at some time. -/
def visitsRod (x : CylinderVertex w h)
    (P : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → Bool) : Prop :=
  ∃ t, (x,t) ∈ shapeVertices (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P

/-- A charged component visits a rod exactly when it occupies an incident
spatial edge, even if its first known vertex there lies on a time bond. -/
theorem visitsRod_iff_exists_spatialIncident (x : CylinderVertex w h)
    {Q P : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → Bool}
    (hP : P ∈ chargedShapes (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      Q (transverseSwap w h M)) :
    visitsRod x P ↔ ∃ e ∈ spatialIncident M x, P e = true := by
  let s := graphFKSrc (M := M) (cylinderSrc (w := w) (h := h))
  let d := graphFKDst (M := M) (cylinderDst (w := w) (h := h))
  constructor
  · rintro ⟨t,a,ha,hx⟩
    by_contra hn
    let c (v : GraphFKVertex (CylinderVertex w h) M) := decide (v.1 = x)
    have hc : fkColorCompatible s d P c := by
      rintro (⟨b,u⟩ | ⟨y,u⟩) he
      · have hb : ¬ (cylinderSrc b = x ∨ cylinderDst b = x) := fun h =>
          hn ⟨_,mem_spatialIncident.mpr ⟨b,h,u,rfl⟩,he⟩
        exact decide_eq_decide.mpr
          ⟨fun hs => (hb (Or.inl hs)).elim,fun hd => (hb (Or.inr hd)).elim⟩
      · rfl
    have hca : c (s a) = true := by
      change s a = (x,t) ∨ d a = (x,t) at hx
      rcases hx with hs | hd
      · rw [hs]
        exact decide_eq_true rfl
      · rw [hc a ha,hd]
        exact decide_eq_true rfl
    have hroot := rootEdges_self_of_mem_chargedShapes s d Q _ hP ha
    apply ((mem_chargedShapes s d Q _).mp hP).1
    unfold seamCharge
    refine Finset.sum_eq_zero fun e _ => ?_
    cases he : P e with
    | false => simp
    | true =>
      have hr : rootEdges s d P (s a) e = true := by rw [hroot,he]
      have hp := (partEdges_eq_true s d P (i := oddPart s d P (s a)) (e := e) hr).1
      have hs : (s e).1 = x :=
        of_decide_eq_true ((fkIntrinsicConnected_color_eq hc (Quotient.exact hp)).trans hca)
      rcases e with ⟨b,u⟩ | ⟨y,u⟩
      · exact (hn ⟨_,mem_spatialIncident.mpr ⟨b,Or.inl hs,u,rfl⟩,he⟩).elim
      · simp [transverseSwap]
  · rintro ⟨e,he,hp⟩
    obtain ⟨b,hb,t,rfl⟩ := mem_spatialIncident.mp he
    exact ⟨t,_,hp,hb.imp (fun h => congrArg (·,t) h) (fun h => congrArg (·,t) h)⟩

end TFIMCKG
