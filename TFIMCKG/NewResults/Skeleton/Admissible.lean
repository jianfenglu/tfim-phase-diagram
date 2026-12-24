module

public import TFIMCKG.NewResults.Skeleton.Probability

/-!
# Support of the skeleton measure

Appendix J.2.1 (J.3), L4864–4874. The sample space may be taken to
be all finite sets of edge masks. Its nonzero atoms are vertex-disjoint
families of connected even charged masks. The product formula holds
also for admissible masks using edges of zero strength.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} (s d : E → V)

/-- Vertices incident to an occupied edge. -/
def shapeVertices (P : E → Bool) : Set V :=
  {x | ∃ e, P e = true ∧ (s e = x ∨ d e = x)}

variable [Fintype V] [Fintype E] (p : E → Bool)

/-- Vertex-disjoint connected even subgraphs of nonzero seam charge. -/
def CompatibleShapes (F : Finset (E → Bool)) : Prop :=
  (∀ P ∈ F, binaryIncidence s d (binaryBit ∘ P) = 0 ∧ seamCharge P p ≠ 0 ∧
    ∀ u ∈ shapeVertices s d P, ∀ v ∈ shapeVertices s d P, fkIntrinsicConnected s d P u v) ∧
  ∀ P ∈ F, ∀ R ∈ F, P ≠ R → Disjoint (shapeVertices s d P) (shapeVertices s d R)

variable {s d p} {F : Finset (E → Bool)} {Q P R : E → Bool}

theorem CompatibleShapes.subset (hF : CompatibleShapes s d p F) :
    F ⊆ chargedShapes s d (shapeUnion F) p := by
  intro P hP
  obtain ⟨_,hp,hc⟩ := hF.1 P hP
  obtain ⟨a,ha⟩ := exists_edge_of_seamCharge_ne_zero hp
  have ha' : s a ∈ shapeVertices s d P := ⟨a,ha,Or.inl rfl⟩
  have hl : P ≤ shapeUnion F := fun e => Bool.le_iff_imp.mpr fun he =>
    (shapeUnion_eq_true F e).mpr ⟨P,hP,he⟩
  have hh (e) (he : shapeUnion F e = true) :
      (s e ∈ shapeVertices s d P ↔ P e = true) ∧
      (d e ∈ shapeVertices s d P ↔ P e = true) := by
    obtain ⟨R,hR,hr⟩ := (shapeUnion_eq_true _ _).mp he
    refine ⟨⟨?_,fun h => ⟨e,h,Or.inl rfl⟩⟩,⟨?_,fun h => ⟨e,h,Or.inr rfl⟩⟩⟩
    · intro hs
      by_cases h : P = R
      · exact h.symm ▸ hr
      exact (Set.disjoint_left.mp (hF.2 P hP R hR h) hs ⟨e,hr,Or.inl rfl⟩).elim
    · intro hd
      by_cases h : P = R
      · exact h.symm ▸ hr
      exact (Set.disjoint_left.mp (hF.2 P hP R hR h) hd ⟨e,hr,Or.inr rfl⟩).elim
  have hcol : fkColorCompatible s d (shapeUnion F) (fun u => decide (u ∈ shapeVertices s d P)) :=
    fun e he => decide_eq_decide.mpr ((hh e he).1.trans (hh e he).2.symm)
  refine (mem_chargedShapes s d _ p).mpr ⟨hp,s a,?_⟩
  funext e
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro he
    have hu := Bool.le_iff_imp.mp (rootEdges_le s d (shapeUnion F) (s a) e) he
    have hv := (partEdges_eq_true s d (shapeUnion F) (i := oddPart s d _ (s a)) (e := e) he).1
    exact (hh e hu).1.mp (of_decide_eq_true
      ((fkIntrinsicConnected_color_eq hcol (Quotient.exact hv)).trans (decide_eq_true ha')))
  · intro he
    have hv : oddPart s d (shapeUnion F) (s e) = oddPart s d (shapeUnion F) (s a) :=
      Quotient.sound (fkIntrinsicConnected_mono hl
        (hc _ ⟨e,he,Or.inl rfl⟩ _ ha'))
    simpa only [rootEdges,partEdges,hv,↓reduceIte] using Bool.le_iff_imp.mp (hl e) he

private theorem shapeVertices_part (hp : P ∈ chargedShapes s d Q p) {a}
    (ha : P a = true) {x} (hx : x ∈ shapeVertices s d P) :
    oddPart s d P x = oddPart s d P (s a) := by
  obtain ⟨e,he,hs|hd⟩ := hx
  · subst x
    rw [← rootEdges_self_of_mem_chargedShapes s d Q p hp ha] at he
    exact (partEdges_eq_true s d P he).1
  · subst x
    rw [← rootEdges_self_of_mem_chargedShapes s d Q p hp ha] at he
    exact (partEdges_eq_true s d P he).2

theorem compatibleShapes_of_subset (hq : binaryIncidence s d (binaryBit ∘ Q) = 0)
    (hF : F ⊆ chargedShapes s d Q p) : CompatibleShapes s d p F := by
  constructor
  · intro P hP
    have hp := (mem_chargedShapes s d Q p).mp (hF hP)
    obtain ⟨a,ha⟩ := exists_edge_of_seamCharge_ne_zero hp.1
    refine ⟨cycle_of_mem_chargedShapes s d Q p hq (hF hP),hp.1,fun u hu v hv => ?_⟩
    exact Quotient.exact ((shapeVertices_part (hF hP) ha hu).trans
      (shapeVertices_part (hF hP) ha hv).symm)
  · intro P hP R hR hne
    obtain ⟨a,ha⟩ := exists_edge_of_seamCharge_ne_zero
      ((mem_chargedShapes s d Q p).mp (hF hP)).1
    refine Set.disjoint_left.mpr fun x hx hr => ?_
    have hp := shapeVertices_part (hF hP) ha hx
    obtain ⟨e,he,he'⟩ := hr
    have hz := chargedShapes_outside s d Q p (hF hP) ha (hF hR) hne.symm he
    exact he'.elim (fun hs => hz.1 (hs.symm ▸ hp)) (fun hd => hz.2 (hd.symm ▸ hp))

theorem compatibleShapes_of_mass_ne_zero {J : E → ℝ}
    (h : skeletonMass s d J p F ≠ 0) : CompatibleShapes s d p F := by
  by_contra hn
  apply h
  unfold skeletonMass skeletonWeight
  have ht (Q) (hf : F ⊆ chargedShapes s d Q p) : cycleMass s d J Q = 0 := by
    have hq : binaryIncidence s d (binaryBit ∘ Q) ≠ 0 :=
      fun he => hn (compatibleShapes_of_subset he hf)
    simp [cycleMass,hq]
  have hh : (∑ Q, if F ⊆ chargedShapes s d Q p then cycleMass s d J Q *
      (-1 : ℝ) ^ (chargedShapes s d Q p \ F).card else 0) = 0 := by
    refine Finset.sum_eq_zero fun Q _ => ?_
    split
    · rename_i hf
      rw [ht Q hf,zero_mul]
    · rfl
  rw [hh,mul_zero,zero_div]

end TFIMCKG
