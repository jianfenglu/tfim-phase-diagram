module
public import TFIMCKG.OrderedAnnulusMaskedChain

/-! A three-leg specialization of normalized masked FK gluing. This
is used both for the rounded middle leg of one face and for the two
sides joined through a genuine corner. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {E V G : Type*} [Fintype E] [Fintype V] [Fintype G]

theorem orderedFKExteriorSlice_maskedJoinThree_ge
    (s d : E ⊕ G → V) (J : E ⊕ G → ℝ) (hJ : ∀ e, 0 ≤ J e) (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight s d J) b)
    (mask : (E → Bool) → E → Bool) (hm : Monotone mask)
    (u x y v : V) (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hP : p ≤ orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b))
      (fun a => fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) (mask a) u x))
    (hQ : q ≤ orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b))
      (fun a => fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) (mask a) x y))
    (hR : r ≤ orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b))
      (fun a => fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) (mask a) y v)) :
    p*q*r ≤ orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b))
      (fun a => fkIntrinsicConnected (s ∘ Sum.inl) (d ∘ Sum.inl) (mask a) u v) := by
  let vtx : ℕ → V
    | 0 => u
    | 1 => x
    | 2 => y
    | _ => v
  let rates : ℕ → ℝ
    | 0 => p
    | 1 => q
    | _ => r
  have h := orderedFKExteriorSlice_maskedChain_ge s d J hJ b hb mask hm 3 vtx rates
    (by intro i hi; interval_cases i <;> assumption)
    (by intro i hi; interval_cases i <;> assumption)
  simpa [Finset.prod_range_succ,vtx,rates] using h

end TFIMCKG
