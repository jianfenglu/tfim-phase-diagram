module
public import TFIMCKG.FiniteFKCorrelation

/-! Changing the literal vertex and edge labels, including independently
reorienting undirected edges, leaves the normalized FK spin-pair
connection probability unchanged. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V V' E E' : Type*} [Fintype V] [Fintype V'] [Fintype E] [Fintype E']

theorem fkFreeConnection_iso (ev : V ≃ V') (ee : E ≃ E')
    (s d : E → V) (J : E → ℝ) (s' d' : E' → V') (J' : E' → ℝ)
    (hJ : ∀ e, J e = J' (ee e))
    (he : ∀ e, (ev (s e) = s' (ee e) ∧ ev (d e) = d' (ee e)) ∨
      (ev (s e) = d' (ee e) ∧ ev (d e) = s' (ee e)))
    (x y : V) :
    fkFreeAverage s d J (fun a => if fkIntrinsicConnected s d a x y then 1 else 0) =
      fkFreeAverage s' d' J' (fun a => if fkIntrinsicConnected s' d' a (ev x) (ev y) then 1 else 0) := by
  classical
  let f := Equiv.arrowCongr ev (Equiv.refl Bool)
  have hf (a : V → Bool) (z : V) : f a (ev z) = a z := by simp [f]
  have hW (a : V → Bool) : fkSpinWeight s d J a = fkSpinWeight s' d' J' (f a) := by
    unfold fkSpinWeight
    apply Fintype.prod_equiv ee
    intro e
    rcases he e with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · rw [hJ e, ← hs, ← hd, hf, hf]
    · rw [hJ e, ← hs, ← hd, hf, hf]
      congr 1
      ring
  rw [← fkFreeSpin_twoPoint_eq_connection, ← fkFreeSpin_twoPoint_eq_connection]
  apply congrArg₂ (· / ·)
  · exact Fintype.sum_equiv f _ _ (fun a => by rw [hf,hf,hW])
  · exact Fintype.sum_equiv f _ _ hW

end TFIMCKG
