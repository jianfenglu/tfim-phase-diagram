module

public import TFIMCKG.NewResults.Annulus.Edge
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases

/-!
# Distinct physical labels for the four elbows

Appendix J.6.2, p. 130, L5184, and J.8.1, pp. 134–135, L5283.
The endpoint pair distinguishes a joint from an internal edge and
determines its quadrant. In each quadrant the rotated spatial label is
injective. For temporal edges use the label directly, since the two
orientations of a two-level time circle share an unordered pair.
-/

@[expose] public section
namespace TFIMCKG

variable (a b M : ℕ) {w n : ℕ} [NeZero w] [NeZero n] (z : CylinderVertex w n)
  (hw : 4*(a+b+a)+4 ≤ w) (hn : 4*(a+b+a)+4 ≤ n)

include hw hn in
private theorem elbowBond_injective (j : Fin 4) : Function.Injective (elbowBond a b z j) := by
  rintro (⟨x,y⟩ | ⟨x,y⟩) (⟨u,v⟩ | ⟨u,v⟩) h
  all_goals
    fin_cases j <;>
      simp [-finRotate_apply, elbowBond, elbowSite_eq a b z hw hn, cylinderDst] at h ⊢
  all_goals exact h

variable [NeZero (a+b+a)]

include hw hn in
private theorem elbowEdge_equal_pairs {i k : ElbowEdge a b M}
    (hi : elbowActive a b M i ∨ ∃ j v, i = .inl (j,.inr v))
    (hk : elbowActive a b M k ∨ ∃ j v, k = .inl (j,.inr v))
    (he : elbowEdge a b M z i = elbowEdge a b M z k) :
    (elbowSrc a b M i = elbowSrc a b M k ∧ elbowDst a b M i = elbowDst a b M k) ∨
    (elbowSrc a b M i = elbowDst a b M k ∧ elbowDst a b M i = elbowSrc a b M k) := by
  have hi' := Sym2.eq_iff.mpr (elbowEdge_endpoints_allTime a b M z hw hn i hi).2
  have hk' := Sym2.eq_iff.mpr (elbowEdge_endpoints_allTime a b M z hw hn k hk).2
  rw [he] at hi'
  simpa only [(elbowVertex a b M z hw hn).injective.eq_iff] using
    Sym2.eq_iff.mp (hi'.symm.trans hk')

include hw hn in
/-- Injectivity still holds if spectator rods retain all their temporal bonds. -/
theorem elbowEdge_injOn_allTime :
    Set.InjOn (elbowEdge a b M z) {i | elbowActive a b M i ∨ ∃ j v, i = .inl (j,.inr v)} := by
  intro i hi k hk he
  have hp := elbowEdge_equal_pairs a b M z hw hn hi hk he
  have hrot : ∀ j : Fin 4, finRotate 4 j ≠ j := by decide
  have hrot2 : ∀ j : Fin 4, finRotate 4 (finRotate 4 j) ≠ j := by decide
  rcases i with ⟨j, ⟨e,t⟩ | ⟨x,t⟩⟩ | ⟨j,p⟩ <;>
    rcases k with ⟨l, ⟨f,u⟩ | ⟨y,u⟩⟩ | ⟨l,q⟩
  · have hj : j = l := hp.elim (fun h => congrArg Prod.fst h.1) (fun h => congrArg Prod.fst h.1)
    subst l
    have h : (elbowBond a b z j e,t) = (elbowBond a b z j f,u) := Sum.inl.inj he
    obtain ⟨hef, rfl⟩ := Prod.mk.inj h
    rw [elbowBond_injective a b z hw hn j hef]
  · cases he
  · simp only [elbowSrc, elbowDst, FourTiles.src, FourTiles.dst, Prod.mk.injEq] at hp
    rcases hp with ⟨⟨rfl,_⟩,⟨h,_⟩⟩ | ⟨⟨h,_⟩,⟨rfl,_⟩⟩ <;> exact (hrot _ h.symm).elim
  · cases he
  · have h : (elbowSite a b z j x,t) = (elbowSite a b z l y,u) := Sum.inr.inj he
    obtain ⟨hxy,rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl⟩ := (elbowSite_eq a b z hw hn).mp hxy
    rfl
  · cases he
  · simp only [elbowSrc, elbowDst, FourTiles.src, FourTiles.dst, Prod.mk.injEq] at hp
    rcases hp with ⟨⟨rfl,_⟩,⟨h,_⟩⟩ | ⟨⟨rfl,_⟩,⟨h,_⟩⟩ <;> exact (hrot _ h).elim
  · cases he
  · simp only [elbowSrc, elbowDst, FourTiles.src, FourTiles.dst, Prod.mk.injEq] at hp
    rcases hp with ⟨⟨rfl,h⟩,_⟩ | ⟨⟨h,_⟩,⟨h',_⟩⟩
    · rw [plusLeft_injective a b M h]
    · exact (hrot2 l (by rw [← h, h'])).elim

include hw hn in
/-- The active source labels place distinct bonds on the torus. -/
theorem elbowEdge_injOn :
    Set.InjOn (elbowEdge a b M z) {i | elbowActive a b M i} :=
  (elbowEdge_injOn_allTime a b M z hw hn).mono (fun _ hi => Or.inl hi)

end TFIMCKG
