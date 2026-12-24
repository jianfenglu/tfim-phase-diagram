module

public import TFIMCKG.NewResults.Charge.Counts
public import TFIMCKG.FiniteFKAssociation

/-!
# Splitting off a rooted component of a parity graph

Appendix I.6.1, p. 115, L4749–4753. Removing all edges in the
component of a vertex preserves the other components. The isolated
vertices left behind carry no charge.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {V E : Type} (s d : E → V) (Q : E → Bool) (x : V)

/-- The occupied edges of the component revealed from the root. -/
def rootEdges := partEdges s d Q (oddPart s d Q x)

theorem oddPart_mono {P R : E → Bool} (h : P ≤ R) {u v : V}
    (he : oddPart s d P u = oddPart s d P v) :
    oddPart s d R u = oddPart s d R v :=
  Quotient.sound (fkIntrinsicConnected_mono h (Quotient.exact he))

private theorem oddPart_iff_of_edge (A : V → Prop)
    (h : ∀ e, Q e = true → (A (s e) ↔ A (d e))) {u v : V}
    (he : oddPart s d Q u = oddPart s d Q v) : A u ↔ A v := by
  have hc : fkColorCompatible s d Q (fun w => decide (A w)) := by
    intro e he
    simp only [h e he]
  simpa using fkIntrinsicConnected_color_eq hc (Quotient.exact he)

private theorem oddPart_restrict {R : E → Bool} (hle : R ≤ Q)
    (h : rootEdges s d Q x ≤ R) (y : V) :
    oddPart s d R y = oddPart s d R x ↔ oddPart s d Q y = oddPart s d Q x := by
  refine ⟨oddPart_mono s d hle,fun he => ?_⟩
  let A (u : V) := oddPart s d Q u = oddPart s d Q x ∧ oddPart s d R u = oddPart s d R x
  have hc (e : E) (he : Q e = true) : A (s e) ↔ A (d e) := by
    by_cases hq : oddPart s d Q (s e) = oddPart s d Q x
    · have hr := h e
      simp [rootEdges,partEdges,hq,he] at hr
      simp only [A, oddPart_edge s d Q he, oddPart_edge s d R (show R e = true from top_unique hr)]
    · simp only [A, ← oddPart_edge s d Q he, hq, false_and]
  exact ((oddPart_iff_of_edge s d Q A hc he).mpr ⟨rfl,rfl⟩).2

private theorem rootEdges_restrict {R : E → Bool} (hle : R ≤ Q)
    (h : rootEdges s d Q x ≤ R) : rootEdges s d R x = rootEdges s d Q x := by
  funext e
  have hh := h e
  simp only [rootEdges,partEdges,oddPart_restrict s d Q x hle h (s e)] at hh ⊢
  split
  next he => exact le_antisymm (hle e) (by simpa only [he, ↓reduceIte] using hh)
  rfl

theorem rootEdges_le : rootEdges s d Q x ≤ Q := by
  intro e
  unfold rootEdges partEdges
  split <;> simp

theorem oddPart_rootEdges (y : V) :
    oddPart s d (rootEdges s d Q x) y = oddPart s d (rootEdges s d Q x) x ↔
      oddPart s d Q y = oddPart s d Q x :=
  oddPart_restrict s d Q x (rootEdges_le s d Q x) le_rfl y

theorem rootEdges_idem : rootEdges s d (rootEdges s d Q x) x = rootEdges s d Q x :=
  rootEdges_restrict s d Q x (rootEdges_le s d Q x) le_rfl

theorem rootEdges_xor {P R : E → Bool} (hP : rootEdges s d P x = P)
    (hR : ∀ e, R e = true → oddPart s d P (s e) ≠ oddPart s d P x ∧
      oddPart s d P (d e) ≠ oddPart s d P x) :
    rootEdges s d (exteriorSpinXor P R) x = P := by
  have hp (e : E) (he : P e = true) : oddPart s d P (s e) = oddPart s d P x :=
    (partEdges_eq_true s d P (i := oddPart s d P x) (e := e)
      (show rootEdges s d P x e = true by rw [hP,he])).1
  have he (e : E) (h : exteriorSpinXor P R e = true) :
      oddPart s d P (s e) = oddPart s d P x ↔ oddPart s d P (d e) = oddPart s d P x := by
    cases hr : R e
    · simp [exteriorSpinXor,hr] at h
      rw [oddPart_edge s d P h]
    · simp only [(hR e hr).1, (hR e hr).2]
  have hle : P ≤ exteriorSpinXor P R := by
    intro e
    cases hr : R e
    · simp [exteriorSpinXor,hr]
    · have hf : P e ≠ true := fun h => (hR e hr).1 (hp e h)
      simp [hf]
  have hle' : rootEdges s d (exteriorSpinXor P R) x ≤ P := by
    intro e
    by_cases h : oddPart s d (exteriorSpinXor P R) (s e) = oddPart s d (exteriorSpinXor P R) x
    · have hx := (oddPart_iff_of_edge s d _ (fun y => oddPart s d P y = oddPart s d P x)
        he h).mpr rfl
      have hr : R e ≠ true := fun h => (hR e h).1 hx
      simp [rootEdges,partEdges,h,exteriorSpinXor,hr]
    · simp [rootEdges,partEdges,h]
  exact (rootEdges_restrict s d _ x hle hle').symm.trans hP

theorem xor_rootEdges_eq (e : E) :
    exteriorSpinXor (rootEdges s d Q x) Q e =
      if oddPart s d Q (s e) = oddPart s d Q x then false else Q e := by
  unfold exteriorSpinXor rootEdges partEdges
  split <;> simp

theorem xor_rootEdges_le : exteriorSpinXor (rootEdges s d Q x) Q ≤ Q := by
  intro e
  rw [xor_rootEdges_eq]
  split <;> simp

theorem xor_rootEdges_outside {e : E} (h : exteriorSpinXor (rootEdges s d Q x) Q e = true) :
    oddPart s d Q (s e) ≠ oddPart s d Q x ∧ oddPart s d Q (d e) ≠ oddPart s d Q x := by
  rw [xor_rootEdges_eq] at h
  split at h
  · contradiction
  next he => exact ⟨he, fun hs => he ((oddPart_edge s d Q h).trans hs)⟩

private theorem xor_rootEdges_cover {y : V} (hy : oddPart s d Q y ≠ oddPart s d Q x) :
    rootEdges s d Q y ≤ exteriorSpinXor (rootEdges s d Q x) Q := by
  intro e
  rw [xor_rootEdges_eq]
  by_cases he : oddPart s d Q (s e) = oddPart s d Q y
  · simp [rootEdges,partEdges,he,hy]
  · simp [rootEdges,partEdges,he]

variable [Fintype E] (p : E → Bool)

private theorem partCharge_xor_rootEdges {y : V} (hy : oddPart s d Q y ≠ oddPart s d Q x) :
    let R := exteriorSpinXor (rootEdges s d Q x) Q
    partCharge s d R p (oddPart s d R y) = partCharge s d Q p (oddPart s d Q y) :=
  congrArg (fun U => seamCharge U p) (rootEdges_restrict s d Q y
    (xor_rootEdges_le s d Q x) (xor_rootEdges_cover s d Q x hy))

private theorem partCharge_xor_rootEdges_ne {y : V}
    (hy : let R := exteriorSpinXor (rootEdges s d Q x) Q
          partCharge s d R p (oddPart s d R y) ≠ 0) :
    oddPart s d Q y ≠ oddPart s d Q x := by
  intro he
  let R := exteriorSpinXor (rootEdges s d Q x) Q
  have h : partEdges s d R (oddPart s d R y) = fun _ => false := by
    funext e
    by_contra! h'
    have hr : partEdges s d R (oddPart s d R y) e = true := by simpa using h'
    have hh := (partEdges_eq_true s d R hr).1
    simp [partEdges,hh] at hr
    exact (xor_rootEdges_outside s d Q x hr).1 ((oddPart_mono s d (xor_rootEdges_le s d Q x)
      hh).trans he)
  apply hy
  change seamCharge (partEdges s d R (oddPart s d R y)) p = 0
  simp [h,seamCharge]

variable [Fintype V]

private theorem chargedCount_xor_rootEdges :
    ((Finset.univ.filter fun i => partCharge s d Q p i ≠ 0).erase (oddPart s d Q x)).card =
      chargedCount s d (exteriorSpinXor (rootEdges s d Q x) Q) p := by
  let R := exteriorSpinXor (rootEdges s d Q x) Q
  have ho (i : OddPart s d Q) : oddPart s d Q i.out = i := Quotient.out_eq i
  rw [chargedCount_eq_card]
  refine Finset.card_bij (fun i _ => oddPart s d R i.out) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hx,hc⟩ := Finset.mem_erase.mp hi
    have he := partCharge_xor_rootEdges s d Q x p (y := i.out) (by rwa [ho])
    rw [ho] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ (Finset.mem_filter.mp hc).2⟩
  · intro i _ j _ he
    simpa only [ho] using oddPart_mono s d (xor_rootEdges_le s d Q x) he
  · intro j hj
    induction j using Quotient.inductionOn with | _ y =>
    have hc := (Finset.mem_filter.mp hj).2
    have hy := partCharge_xor_rootEdges_ne s d Q x p (y := y) hc
    refine ⟨oddPart s d Q y, Finset.mem_erase.mpr ⟨hy, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
    · rw [← partCharge_xor_rootEdges s d Q x p hy]
      exact hc
    · exact (oddPart_restrict s d Q y (xor_rootEdges_le s d Q x)
        (xor_rootEdges_cover s d Q x hy) _).mpr (ho _)

/-- Revealing a component contributes its aggregate parity to the count. -/
theorem chargedCount_rootEdges :
    chargedCount s d Q p =
      (if seamCharge (rootEdges s d Q x) p ≠ 0 then 1 else 0) +
        chargedCount s d (exteriorSpinXor (rootEdges s d Q x) Q) p := by
  rw [chargedCount_eq_card, ← chargedCount_xor_rootEdges]
  let S := Finset.univ.filter fun i => partCharge s d Q p i ≠ 0
  have hm : oddPart s d Q x ∈ S ↔ seamCharge (rootEdges s d Q x) p ≠ 0 := by
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  split
  next h => exact (Nat.add_comm _ _ |>.trans (Finset.card_erase_add_one (hm.mpr h))).symm
  next h => rw [zero_add, Finset.erase_eq_of_notMem (mt hm.mp h)]

end TFIMCKG
