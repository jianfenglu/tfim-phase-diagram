module

public import TFIMCKG.NewResults.Wire.Cycle
public import TFIMCKG.NewResults.Wire.Cost

/-!
# Inserting a pair on an empty spatial bond

Appendix J.9.2, L5379–5381. Recover both time slots from the
spatial part of the output. Once the two times are known, toggling
the same rectangle recovers the entire input, including its rods.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Wire
open scoped Classical

variable {R E : Type} [DecidableEq R] [DecidableEq E] {M : ℕ}
  (s d : E → R) (e : E)

def early (u : Times M) : Fin (M+1) := ⟨u.1,by omega⟩

def late (u : Times M) : Fin (M+1) := ⟨(M+1)/2 + u.2,by omega⟩

theorem early_lt (u v : Times M) : early u < late v := by
  simp only [early,late,Fin.lt_def]
  omega

/-- At least one spatial copy of the bond is present. -/
def bridged (Q : GraphFKEdge R E M → Bool) : Prop := ∃ t, Q (.inl (e,t)) = true

def pair (x : Times M × (GraphFKEdge R E M → Bool)) :=
  exteriorSpinXor x.2 (band s d e (early x.1) (late x.1))

variable {e} {x y : Times M × (GraphFKEdge R E M → Bool)}

theorem pair_iff (hx : ¬ bridged e x.2) (t : Fin (M+1)) :
    pair s d e x (.inl (e,t)) = true ↔ t = early x.1 ∨ t = late x.1 := by
  have h : x.2 (.inl (e,t)) = false := Bool.eq_false_iff.mpr fun he => hx ⟨t,he⟩
  simp [pair,exteriorSpinXor,h,band_space]

theorem pair_bridged (hx : ¬ bridged e x.2) : bridged e (pair s d e x) :=
  ⟨early x.1,(pair_iff s d hx _).mpr (Or.inl rfl)⟩

theorem pair_injective (hx : ¬ bridged e x.2) (hy : ¬ bridged e y.2)
    (h : pair s d e x = pair s d e y) : x = y := by
  have ht (t : Fin (M+1)) : t = early x.1 ∨ t = late x.1 → t = early y.1 ∨ t = late y.1 := by
    rw [← pair_iff s d hx,← pair_iff s d hy,h]
    exact id
  have h₁ := (ht _ (Or.inl rfl)).resolve_right (early_lt x.1 y.1).ne
  have h₂ := (ht _ (Or.inr rfl)).resolve_left (early_lt y.1 x.1).ne'
  have h' : x.1 = y.1 := by
    simp only [early,late,Fin.mk.injEq,add_right_inj] at h₁ h₂
    exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)
  refine Prod.ext h' ?_
  unfold pair at h
  rw [h'] at h
  funext i
  have he := congrFun h i
  simp only [exteriorSpinXor] at he
  cases h₀ : band s d e (early y.1) (late y.1) i <;> simpa [h₀] using he

theorem pair_elsewhere (f : E) (hf : f ≠ e) (t : Fin (M+1)) :
    pair s d e x (.inl (f,t)) = x.2 (.inl (f,t)) := by
  simp [pair,exteriorSpinXor,band,hf]

theorem pair_remote (r : R) (hs : r ≠ s e) (hd : r ≠ d e) (t : Fin (M+1)) :
    pair s d e x (.inr (r,t)) = x.2 (.inr (r,t)) := by
  simp [pair,exteriorSpinXor,band,hs,hd]

end TFIMCKG.Wire
