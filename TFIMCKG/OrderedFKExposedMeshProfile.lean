module
public import TFIMCKG.OrderedFKMeshCorridorRates

/-! Literal restriction to an exposed spatial patch of the sampled
mesh. The exposure does not inspect unretained bonds. Connectivity
starting at an exposed column cannot leave the exposed vertex set
when all retained spatial edges have both endpoints there. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E]

def orderedMeshExposedCells (M : ℕ) (old : E → Bool) (X : Finset V) :
    Finset (GraphFKEdge V E M) :=
  Finset.univ.filter fun
    | .inl (e,_) => old e = true
    | .inr (x,_) => x ∈ X

omit [Fintype V] [Fintype E] in
def orderedMeshExpose {M : ℕ} (S : Finset (GraphFKEdge V E M))
    (w : GraphFKEdge V E M → Bool) (e : GraphFKEdge V E M) : Bool :=
  if e ∈ S then w e else false

omit [Fintype V] [Fintype E] in
theorem orderedMeshExpose_le {M : ℕ} (S : Finset (GraphFKEdge V E M))
    (w : GraphFKEdge V E M → Bool) : orderedMeshExpose S w ≤ w := by
  intro e
  unfold orderedMeshExpose
  split
  · exact le_rfl
  · exact Bool.false_le _

omit [Fintype V] [Fintype E] in
theorem orderedMeshExpose_eventSupport {M : ℕ} (S : Finset (GraphFKEdge V E M))
    (x : GraphFKEdge V E M → Bool) :
    orderedFKEventSupport S (fun w => orderedMeshExpose S w = x) := by
  intro e he w b
  suffices hh : orderedMeshExpose S
      (@Function.update _ _ (fun a b => Classical.propDecidable (a = b)) w e b) =
      orderedMeshExpose S w by
    change orderedMeshExpose S (@Function.update _ _ (fun a b => Classical.propDecidable (a = b)) w e b) = x ↔ orderedMeshExpose S w = x
    rw [hh]
  funext z
  by_cases hz : z ∈ S
  · have hneq : z ≠ e := fun h => he (h ▸ hz)
    unfold orderedMeshExpose
    rw [ite_eq_left hz,ite_eq_left hz]
    exact @Function.update_of_ne _ _ (fun a b => Classical.propDecidable (a = b)) _ _ hneq b w
  · simp [orderedMeshExpose,hz]

/-- Restricting the exposed bond bits loses no actual path from a
vertex in the exposed region. Time columns outside the region are
irrelevant because no spatial bridge of the old geometry reaches them. -/
theorem orderedMeshExpose_connection_of_old {M : ℕ}
    (s d : E → V) (old : E → Bool) (X : Finset V)
    (hs : ∀ e, old e = true → s e ∈ X ∧ d e ∈ X)
    (w : GraphFKEdge V E M → Bool) {a b : GraphFKVertex V M}
    (hconn : fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) (maskedGraphMesh old w) a b) :
    (a.1 ∈ X ↔ b.1 ∈ X) ∧ (a.1 ∈ X →
      fkIntrinsicConnected (graphFKSrc s) (graphFKDst d)
        (orderedMeshExpose (orderedMeshExposedCells M old X) w) a b) := by
  let P := orderedMeshExpose (orderedMeshExposedCells M old X) w
  induction hconn with
  | refl x =>
    exact ⟨Iff.rfl,fun _ => Relation.EqvGen.refl x⟩
  | symm a b _ ih =>
    exact ⟨ih.1.symm,fun hb => Relation.EqvGen.symm _ _ (ih.2 (ih.1.mpr hb))⟩
  | trans a b c _ _ h₁ h₂ =>
    exact ⟨h₁.1.trans h₂.1,fun ha => Relation.EqvGen.trans _ _ _ (h₁.2 ha) (h₂.2 (h₁.1.mp ha))⟩
  | rel a b he =>
    obtain ⟨e,he,rfl,rfl⟩ := he
    rcases e with (⟨e,t⟩|⟨x,t⟩)
    · have hm : old e = true := Bool.and_eq_true_iff.mp he |>.1
      have hw : w (.inl (e,t)) = true := Bool.and_eq_true_iff.mp he |>.2
      have hX := hs e hm
      refine ⟨⟨fun _ => hX.2,fun _ => hX.1⟩,fun _ => Relation.EqvGen.rel _ _ ⟨.inl (e,t),?_,rfl,rfl⟩⟩
      have hCell : (.inl (e,t) : GraphFKEdge V E M) ∈ orderedMeshExposedCells M old X := by
        unfold orderedMeshExposedCells
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
      simp [orderedMeshExpose,hCell,hw]
    · refine ⟨Iff.rfl,fun hx => Relation.EqvGen.rel _ _ ⟨.inr (x,t),?_,rfl,rfl⟩⟩
      have hCell : (.inr (x,t) : GraphFKEdge V E M) ∈ orderedMeshExposedCells M old X := by
        unfold orderedMeshExposedCells
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
      change w (.inr (x,t)) = true at he
      simpa [orderedMeshExpose,hCell] using he

/-- All old exposed connections embed into a full graph whose
retained spatial mask contains the old mask. -/
theorem orderedMeshExpose_le_new {M : ℕ}
    (old newMask : E → Bool) (h : old ≤ newMask) (X : Finset V)
    (w : GraphFKEdge V E M → Bool) :
    orderedMeshExpose (orderedMeshExposedCells M old X) w ≤ maskedGraphMesh newMask w := by
  intro a
  cases a with
  | inl z =>
    by_cases ho : old z.1 = true
    · have hnew : newMask z.1 = true := by
        have hh := h z.1
        rw [ho] at hh
        cases hp : newMask z.1
        · exact ((by decide : ¬((true : Bool) ≤ false)) (hp ▸ hh)).elim
        · rfl
      have hmem : (.inl z : GraphFKEdge V E M) ∈ orderedMeshExposedCells M old X :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩
      simp [orderedMeshExpose,hmem,maskedGraphMesh,hnew]
    · have hn : (.inl z : GraphFKEdge V E M) ∉ orderedMeshExposedCells M old X := by
        intro hm
        exact ho (Finset.mem_filter.mp hm).2
      simpa only [orderedMeshExpose,ite_eq_right hn] using Bool.false_le (maskedGraphMesh newMask w (.inl z))
  | inr z =>
    exact orderedMeshExpose_le (orderedMeshExposedCells M old X) w (.inr z)

end TFIMCKG
