module
public import TFIMCKG.Unconditional.Sharpness.OSSS
public import TFIMCKG.OrderedFKMonotoneFiniteCoupling

/-!
Expose the component of a fixed vertex in a finite graph. A bit is
queried only if one of its endpoints is joined to the starting point.
This applies to the ghost component as well as to ordinary vertices.
-/
@[expose] public noncomputable section
namespace TFIMCKG.Sharpness
open scoped Classical
variable {V E : Type} (s d : E → V) (o u : V)

def reach (a : E → Bool) : ℝ := if fkIntrinsicConnected s d a o u then 1 else 0

def touch (e : E) (a : E → Bool) : ℝ :=
  if fkIntrinsicConnected s d a o (s e) ∨ fkIntrinsicConnected s d a o (d e) then 1 else 0

theorem reach_nonneg : 0 ≤ reach s d o u := fun _ => ite_nonneg zero_le_one le_rfl

theorem reach_monotone : Monotone (reach s d o u) := by
  intro a b h
  by_cases h₁ : fkIntrinsicConnected s d a o u
  · simp [reach,h₁,fkIntrinsicConnected_mono h h₁]
  · exact (show reach s d o u a = 0 from ite_eq_right h₁).trans_le (reach_nonneg s d o u b)

theorem touch_le (e : E) (a : E → Bool) : touch s d o e a ≤ 1 := by
  unfold touch
  split <;> norm_num

theorem touch_le_sum (e : E) (a : E → Bool) :
    touch s d o e a ≤ reach s d o (s e) a + reach s d o (d e) a := by
  unfold touch reach
  split_ifs <;> first | norm_num; done | tauto

private theorem freeze (a b : E → Bool)
    (h : ∀ e, b e = true →
      (fkIntrinsicConnected s d a o (s e) ↔ fkIntrinsicConnected s d a o (d e)))
    {x y : V} (hc : fkIntrinsicConnected s d b x y) :
    fkIntrinsicConnected s d a o x ↔ fkIntrinsicConnected s d a o y := by
  induction hc with
  | rel x y hxy =>
    obtain ⟨e,he,rfl,rfl⟩ := hxy
    exact h e he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem cluster_queries : Law.Queries (reach s d o u) (touch s d o) := by
  intro S x h
  let a (e : E) := if e ∈ S then x e else false
  have low (b : E → Bool) (hb : Set.EqOn x b (↑S : Set E)) : a ≤ b := by
    intro e
    by_cases he : e ∈ S
    · simpa only [a, he, ite_true] using (hb he).le
    · simp [a,he]
  by_cases test : ∃ e, e ∉ S ∧ (fkIntrinsicConnected s d a o (s e) ∨
      fkIntrinsicConnected s d a o (d e))
  · obtain ⟨e,he,hc⟩ := test
    exact ⟨e,he,fun b hb => ite_eq_left (hc.imp (fkIntrinsicConnected_mono (low b hb))
      (fkIntrinsicConnected_mono (low b hb)))⟩
  have result (b : E → Bool) (hb : Set.EqOn x b (↑S : Set E)) :
      reach s d o u b = reach s d o u a := by
    have edge (e : E) (he : b e = true) :
        fkIntrinsicConnected s d a o (s e) ↔ fkIntrinsicConnected s d a o (d e) := by
      by_cases hs : e ∈ S
      · have hp : a e = true := (ite_eq_left hs).trans ((hb hs).trans he)
        have c : fkIntrinsicConnected s d a (s e) (d e) := .rel _ _ ⟨e,hp,rfl,rfl⟩
        exact ⟨fun H => .trans _ _ _ H c, fun H => .trans _ _ _ H (.symm _ _ c)⟩
      exact ⟨fun c => (test ⟨e,hs,.inl c⟩).elim, fun c => (test ⟨e,hs,.inr c⟩).elim⟩
    have iff : fkIntrinsicConnected s d b o u ↔ fkIntrinsicConnected s d a o u :=
      ⟨fun c => (freeze s d o a b edge c).mp (.refl _), fkIntrinsicConnected_mono (low b hb)⟩
    simp only [reach,iff]
  exact (h (fun b hb => (result b hb).trans (result x (fun _ _ => rfl)).symm)).elim

variable [Fintype V] [Fintype E] (J : E → ℝ) (hJ : ∀ i, 0 < J i)

def bonds (hJ : ∀ i, 0 < J i) : Law E where
  w := fkFreeBondMarginal s d J
  pos := orderedFKBondMarginal_strictPos s d J hJ
  lattice := fkFreeBondMarginal_logsupermodular s d J fun i => (hJ i).le

theorem bonds_average (hJ : ∀ i, 0 < J i) (f : (E → Bool) → ℝ) :
    (bonds s d J hJ).avg f = fkFreeAverage s d J f := rfl

include hJ in
theorem cluster_osss :
    fkFreeAverage s d J (reach s d o u) * (1 - fkFreeAverage s d J (reach s d o u)) ≤
      ∑ i, fkFreeAverage s d J (touch s d o i) *
        (bonds s d J hJ).cov (reach s d o u) (Law.bit i) := by
  refine (bonds s d J hJ).osss _ _ (reach_nonneg s d o u) (reach_monotone s d o u)
    ?_ (fun _ _ => ite_nonneg zero_le_one le_rfl) (cluster_queries s d o u)
  intro a
  unfold reach
  split <;> simp

end TFIMCKG.Sharpness
