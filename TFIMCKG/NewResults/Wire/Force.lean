module

public import TFIMCKG.NewResults.Wire.Insert
public import TFIMCKG.NewResults.Wire.Weight

/-!
# Forcing bridges conditionally on all exterior data

Appendix J.9.2, L5379–5381. Every boundary port is among the
preserved labels. Each step of the induction also preserves the
witnesses for the previous steps.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Wire
open scoped Classical

variable {R E : Type} {M : ℕ} {D : Finset R} {S : Finset E}
  {P Q U : GraphFKEdge R E M → Bool}

/-- Only vertical labels over D and spatial copies of S may change. -/
structure Same (D : Finset R) (S : Finset E) (P Q : GraphFKEdge R E M → Bool) : Prop where
  space : ∀ e ∉ S, ∀ t, P (.inl (e,t)) = Q (.inl (e,t))
  time : ∀ r ∉ D, ∀ t, P (.inr (r,t)) = Q (.inr (r,t))

theorem Same.refl (P : GraphFKEdge R E M → Bool) : Same D S P P :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem Same.symm (h : Same D S P Q) : Same D S Q P :=
  ⟨fun e he t => (h.space e he t).symm,fun r hr t => (h.time r hr t).symm⟩

theorem Same.trans (h : Same D S P Q) (k : Same D S Q U) : Same D S P U :=
  ⟨fun e he t => (h.space e he t).trans (k.space e he t),
    fun r hr t => (h.time r hr t).trans (k.time r hr t)⟩

theorem Same.sup_right (h : Same D S P Q) (W : GraphFKEdge R E M → Bool) :
    Same D S (P ⊔ W) (Q ⊔ W) :=
  ⟨fun e he t => congrArg (· ⊔ W _) (h.space e he t),
   fun r hr t => congrArg (· ⊔ W _) (h.time r hr t)⟩

variable [Fintype R] [Fintype E] {K g : ℝ} (s d : E → R) {J : E → ℝ}
  {A : (GraphFKEdge R E M → Bool) → Prop}

/-- The loss per bond is independent of the number of slots. -/
theorem force_one (hM : 1 ≤ M) (hJ : 0 ≤ J) (hg : 0 < g) (e : E)
    (hne : s e ≠ d e) (hK : 0 < J e)
    (ha : ∀ x, A x.2 → ¬ bridged e x.2 → A (pair s d e x)) :
    let μ := cycleMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    price (J e) g * orderedMeasuredEventMass μ A ≤
      orderedMeasuredEventMass μ (fun Q => A Q ∧ bridged e Q) := by
  intro μ
  refine insert_bound
    (cycleMass_nonneg _ _ _ (graphFKCoupling_nonneg M J g hg hJ))
    (S := bridged e) (fun _ h hb => ⟨h,hb⟩) (pair s d e)
    (fun x h hb => ⟨ha x h hb,pair_bridged s d hb⟩)
    (fun _ hx _ hy => pair_injective s d hx.2 hy.2) ?_
    (gain_pos hK g).le (gain_le hM hK g)
  intro x _ _
  exact toggle_cost s d hJ hg e _ _ (early_lt x.1 x.1) _
    (band_even s d e _ _ hne (early_lt x.1 x.1)) (band_space s d e _ _) (band_time s d e _ _) _

theorem force_bonds (hM : 1 ≤ M) (hJ : 0 ≤ J) (hg : 0 < g) (hK : 0 < K)
    (hs : ∀ e ∈ S, s e ∈ D ∧ d e ∈ D ∧ s e ≠ d e ∧ J e = K)
    (ha : ∀ P Q, Same D S P Q → A P → A Q) :
    let μ := cycleMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    price K g ^ S.card * orderedMeasuredEventMass μ A ≤
      orderedMeasuredEventMass μ (fun Q => A Q ∧ ∀ e ∈ S, bridged e Q) := by
  intro μ
  suffices ∀ T : Finset E, T ⊆ S → price K g ^ T.card * orderedMeasuredEventMass μ A ≤
      orderedMeasuredEventMass μ (fun Q => A Q ∧ ∀ e ∈ T, bridged e Q) from
    this _ (Finset.Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | insert e T he ih =>
    intro ht
    obtain ⟨heS,hT⟩ := Finset.insert_subset_iff.mp ht
    obtain ⟨h₁,h₂,hne,hk⟩ := hs e heS
    let B (Q) := A Q ∧ ∀ f ∈ T, bridged f Q
    have hb : ∀ x, B x.2 → ¬ bridged e x.2 → B (pair s d e x) := by
      intro x hx _
      have hh : Same D S (pair s d e x) x.2 := by
        refine ⟨fun f hf => pair_elsewhere s d f (fun h => hf (h.symm ▸ heS)),
          fun r hr => pair_remote s d r (fun h => hr (h.symm ▸ h₁))
            (fun h => hr (h.symm ▸ h₂))⟩
      refine ⟨ha _ _ hh.symm hx.1,?_⟩
      intro f hf
      obtain ⟨t,ht'⟩ := hx.2 f hf
      exact ⟨t,(pair_elsewhere (x := x) (e := e) s d f (fun h => he (h ▸ hf)) t).trans ht'⟩
    rw [Finset.card_insert_of_notMem he,pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih hT) (price_pos hK g).le).trans ?_
    have h := force_one s d hM hJ hg e hne (hk.symm ▸ hK) hb
    rw [hk] at h
    simpa only [Finset.forall_mem_insert,B,and_assoc,and_left_comm,and_comm] using h

end TFIMCKG.Wire
