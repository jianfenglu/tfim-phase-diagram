module
public import TFIMCKG.CriticalGhostPin
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact peeling of free exterior degree-one leaves. This is the
free extremal boundary identification in the local line comparison. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
variable {V E U : Type*}

def fkLeafSrc (s : E → V) (a : U → V) : E ⊕ U → V ⊕ U :=
  Sum.elim (Sum.inl ∘ s) (Sum.inl ∘ a)

def fkLeafDst (d : E → V) : E ⊕ U → V ⊕ U :=
  Sum.elim (Sum.inl ∘ d) Sum.inr

variable [Fintype V] [Fintype E] [Fintype U]

omit [Fintype V] in
private theorem fkLeafFactor (s d : E → V) (a : U → V) (J : E → ℝ) (K : U → ℝ)
    (z : V → Bool) (w : U → Bool) :
    fkSpinWeight (fkLeafSrc s a) (fkLeafDst d) (Sum.elim J K) (Sum.elim z w) =
      fkSpinWeight s d J z * ∏ u, Real.exp (K u * spin (z (a u)) * spin (w u)) := by
  unfold fkSpinWeight
  rw [Fintype.prod_sum_type]
  rfl

omit [Fintype V] [Fintype E] in
private theorem fkLeafFactor_sum (a : U → V) (K : U → ℝ) (z : V → Bool) :
    (∑ w : U → Bool, ∏ u, Real.exp (K u * spin (z (a u)) * spin (w u))) =
      ∏ u, (Real.exp (K u) + Real.exp (-K u)) := by
  let f (u : U) (b : Bool) := Real.exp (K u * spin (z (a u)) * spin b)
  have hf := (Fintype.prod_sum f).symm
  change (∑ w : U → Bool, ∏ u, f u (w u)) = _
  calc
    _ = ∏ u, ∑ b, f u b := by
      convert hf using 1
    _ = _ := by
      apply Finset.prod_congr rfl
      intro u _
      rw [Fintype.sum_bool]
      cases he : z (a u) <;> simp [f,he,spin,add_comm]

/-- Any measured observable of the core has the same normalized
finite Ising mean after adding one free pendant spin per leaf. -/
theorem fkLeafSpinObservable_eq_core (s d : E → V) (a : U → V)
    (J : E → ℝ) (K : U → ℝ) (F : (V → Bool) → ℝ) :
    (∑ z : V ⊕ U → Bool, F (z ∘ Sum.inl) * fkSpinWeight (fkLeafSrc s a) (fkLeafDst d)
      (Sum.elim J K) z) / (∑ z : V ⊕ U → Bool,
        fkSpinWeight (fkLeafSrc s a) (fkLeafDst d) (Sum.elim J K) z) =
    (∑ z : V → Bool, F z * fkSpinWeight s d J z) /
      (∑ z : V → Bool, fkSpinWeight s d J z) := by
  let C := ∏ u, (Real.exp (K u) + Real.exp (-K u))
  have hC : 0 < C := Finset.prod_pos (fun _ _ => by positivity)
  let e := (Equiv.sumArrowEquivProdArrow V U Bool).symm
  have h (F : (V → Bool) → ℝ) :
      (∑ z : V ⊕ U → Bool, F (z ∘ Sum.inl) * fkSpinWeight (fkLeafSrc s a) (fkLeafDst d)
        (Sum.elim J K) z) = (∑ z : V → Bool, F z * fkSpinWeight s d J z)*C := by
    let G (z : V ⊕ U → Bool) := F (z ∘ Sum.inl) *
      fkSpinWeight (fkLeafSrc s a) (fkLeafDst d) (Sum.elim J K) z
    change (∑ z, G z) = _
    rw [← e.sum_comp G,Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr (by ext; simp)
    intro z _
    have he (w : U → Bool) : G (e (z,w)) =
        (F z * fkSpinWeight s d J z) * ∏ u, Real.exp (K u * spin (z (a u)) * spin (w u)) := by
      change F z * fkSpinWeight (fkLeafSrc s a) (fkLeafDst d) (Sum.elim J K) (Sum.elim z w) = _
      rw [fkLeafFactor]
      ring
    simp_rw [he]
    rw [← Finset.mul_sum,fkLeafFactor_sum]
  have hnum := h F
  have hden := h (fun _ => 1)
  simp only [one_mul] at hden
  rw [hnum,hden]
  exact mul_div_mul_right _ _ hC.ne'

/-- Peeling those leaves does not affect the actual FK connection
probability of any pair of core vertices, including the pinned ghost
and the central physical spin. -/
theorem fkLeafConnection_eq_core (s d : E → V) (a : U → V)
    (J : E → ℝ) (K : U → ℝ) (x y : V) :
    fkFreeAverage (fkLeafSrc s a) (fkLeafDst d) (Sum.elim J K)
      (fun w => if fkIntrinsicConnected (fkLeafSrc s a) (fkLeafDst d) w (.inl x) (.inl y) then 1 else 0) =
    fkFreeAverage s d J (fun w => if fkIntrinsicConnected s d w x y then 1 else 0) := by
  rw [← fkFreeSpin_twoPoint_eq_connection,← fkFreeSpin_twoPoint_eq_connection]
  have h := fkLeafSpinObservable_eq_core s d a J K (fun z => spin (z x)*spin (z y))
  convert h using 2 <;>
    apply Finset.sum_congr (by ext z; simp) <;> intro z _ <;> rfl

end TFIMCKG
