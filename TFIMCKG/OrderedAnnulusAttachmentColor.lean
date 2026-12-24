module
public import TFIMCKG.OrderedAnnulusPatchColor
public import Mathlib.Combinatorics.Pigeonhole

/-! The attachment-color rate in Proposition 3.7, once each
literal trial has a tangential locality certificate. Uniform
conditional trial estimates interact through unreadness only. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedAnnulusPatchColor_weighted {L R : ℕ} (I : Finset (Fin (2*L)))
    (v : Fin (2*L) → ℝ) :
    ∃ c : Bool × Fin (2*R+1),
      (∑ i ∈ I,v i)/((2*(2*R+1):ℕ):ℝ) ≤
        ∑ i ∈ I with orderedAnnulusPatchColor L R i = c,v i := by
  let K := Bool × Fin (2*R+1)
  let c : Fin (2*L) → K := orderedAnnulusPatchColor L R
  let b := (∑ i ∈ I,v i)/((2*(2*R+1):ℕ):ℝ)
  have hb : (Finset.univ : Finset K).card • b ≤ ∑ i ∈ I,v i := by
    rw [Finset.card_univ,orderedAnnulusPatchColor_card,nsmul_eq_mul]
    unfold b
    have h : (2*(2*R+1):ℕ) ≠ 0 := by positivity
    field_simp
    exact le_rfl
  obtain ⟨k,_,hk⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (s:=I) (f:=c) (w:=v) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)
    Finset.univ_nonempty hb
  exact ⟨k,hk⟩

theorem orderedAnnulusAttachments_failure_le {L R : ℕ} {E V : Type*} [Fintype E] [Fintype V]
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hL : 2*R < L)
    (A : (E → Bool) → Prop) (I : Finset (Fin (2*L)))
    (S : Fin (2*L) → Finset E) (B : Fin (2*L) → (E → Bool) → Prop)
    (hOverlap : ∀ p q : Fin (2*L), p.val < q.val → (∃ e, e ∈ S p ∧ e ∈ S q) →
      q.val-p.val ≤ 2*R ∨ 2*L-(q.val-p.val) ≤ 2*R)
    (κ : ℝ) (hκ : 0 ≤ κ) (v : Fin (2*L) → ℝ)
    (hA : ∀ i ∈ I, ∀ e ∈ S i, orderedFKDoesNotRead A e)
    (hS : ∀ i ∈ I, orderedFKEventSupport (S i) (B i))
    (hv : ∀ i ∈ I, κ*v i ≤ 1)
    (hTrial : ∀ i ∈ I, orderedFKUniformTrial s d J (S i) (B i) (κ*v i)) :
    orderedFKEventMass s d J (fun ω => A ω ∧ ∀ i ∈ I, ¬B i ω) ≤
      Real.exp (-κ*((∑ i ∈ I,v i)/((2*(2*R+1):ℕ):ℝ))) * orderedFKEventMass s d J A := by
  obtain ⟨c,hc⟩ := orderedAnnulusPatchColor_weighted (R:=R) I v
  let D := I.filter (fun i => orderedAnnulusPatchColor L R i = c)
  have hDI : D ⊆ I := Finset.filter_subset _ _
  have hDis (i) (hi : i ∈ D) (j) (hj : j ∈ D) (hne : i ≠ j) : Disjoint (S i) (S j) :=
    orderedAnnulusPatchColor_disjoint hL S hOverlap hne
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have hNone := orderedFKDisjointTrials_none_le s d J A D S B (fun i => κ*v i)
    (fun i hi => hA i (hDI hi)) hDis (fun i hi => hS i (hDI hi))
    (fun i hi => hv i (hDI hi)) (fun i hi => hTrial i (hDI hi))
  have hMono : orderedFKEventMass s d J (fun ω => A ω ∧ ∀ i ∈ I, ¬B i ω) ≤
      orderedFKEventMass s d J (fun ω => A ω ∧ ∀ i ∈ D, ¬B i ω) :=
    orderedFKEventMass_mono _ _ _ hJ (fun a ha => ⟨ha.1,fun i hi => ha.2 i (hDI hi)⟩)
  have hExp : (∏ i ∈ D,(1-κ*v i)) ≤ Real.exp (-κ*((∑ i ∈ I,v i)/((2*(2*R+1):ℕ):ℝ))) := by
    calc
      _ ≤ ∏ i ∈ D,Real.exp (-κ*v i) := by
        apply Finset.prod_le_prod₀
        · intro i hi; exact sub_nonneg.mpr (hv i (hDI hi))
        · intro i _; linarith only [Real.add_one_le_exp (-κ*v i)]
      _ = Real.exp (-κ*(∑ i ∈ D,v i)) := by rw [← Real.exp_sum,Finset.mul_sum]
      _ ≤ _ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hc (neg_nonpos.mpr hκ))
  have hZ : 0 ≤ orderedFKEventMass s d J A := by
    unfold orderedFKEventMass
    exact Finset.sum_nonneg (fun _ _ => by split <;> simp [fkFreeBondMarginal_nonneg s d J hJ])
  exact hMono.trans (hNone.trans (mul_le_mul_of_nonneg_right hExp hZ))

end TFIMCKG
