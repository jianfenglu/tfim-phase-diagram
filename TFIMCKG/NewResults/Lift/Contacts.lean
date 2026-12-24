module

public import TFIMCKG.NewResults.Lift.TwoParts

/-!
# Two predetermined contacts suffice for a global obstruction

Appendix J.10.1–3, L5480–5504. Orient the first selected component
relative to the second in each of two ways. Neither labeling can
descend to the spatial projection. Every labeling has the relative
orientation of one of those two tests, up to global reversal.
-/

public section
namespace TFIMCKG
open scoped Classical

variable {V E R : Type} (s d : E → V) (p : E → Bool) (π : V → R)
  {P Q : E → Bool} {x : SpinConfig V}

private theorem opposite_contact (A : V → Prop)
    (ha : ∀ e, Q e = true → A (s e) ∧ A (d e)) (hx : fkTwistCompatible s d p Q x)
    (hn : ¬ ∃ c : R → Bool, fkTwistCompatible s d p Q (c ∘ π)) :
    ∃ u v, A u ∧ A v ∧ π u = π v ∧ x u ≠ x v := by
  by_contra! h
  let c := fun r => decide (∃ u, A u ∧ π u = r ∧ x u = true)
  have he (v) (hv : A v) : c (π v) = x v := by
    rw [Bool.eq_iff_iff, show c (π v) = true ↔ _ from decide_eq_true_iff]
    exact ⟨fun ⟨u,hu,he,ht⟩ => (h u v hu hv he).symm.trans ht,
      fun ht => ⟨v,hv,rfl,ht⟩⟩
  apply hn
  refine ⟨c, fun e hQ => ?_⟩
  simp only [Function.comp_apply,he _ (ha e hQ).1,he _ (ha e hQ).2,hx e hQ]

private theorem relative_contact {i j : OddPart s d P} (hQ : Q ≤ P)
    (ha : ∀ e, Q e = true → oddPart s d P (s e) = i ∨ oddPart s d P (s e) = j)
    (hx : fkTwistCompatible s d p P x)
    (hn : ¬ ∃ c : R → Bool, fkTwistCompatible s d p Q (c ∘ π)) :
    let A := fun v => oddPart s d P v = i ∨ oddPart s d P v = j
    ∃ u v : Bool → V, (∀ b, A (u b) ∧ A (v b) ∧ π (u b) = π (v b)) ∧
      ∀ y, fkTwistCompatible s d p P y → ∃ b, y (u b) ≠ y (v b) := by
  intro A
  let z := fun (b : Bool) (v : V) => x v ^^ (if oddPart s d P v = i then b else false)
  have hc (b) : fkTwistCompatible s d p Q (z b) := by
    intro e he
    have hp := Bool.le_iff_imp.mp (hQ e) he
    simp only [z,hx e hp,oddPart_edge s d P hp]
    exact (show ∀ a b c : Bool, ((a ^^ b) ^^ c) = ((a ^^ c) ^^ b) by decide) _ _ _
  have hA (e) (he : Q e = true) : A (s e) ∧ A (d e) := by
    refine ⟨ha e he,?_⟩
    unfold A
    rw [← oddPart_edge s d P (Bool.le_iff_imp.mp (hQ e) he)]
    exact ha e he
  choose u v h using fun b => opposite_contact s d p π A hA (hc b) hn
  refine ⟨u,v,fun b => ⟨(h b).1,(h b).2.1,(h b).2.2.1⟩,?_⟩
  intro y hy
  have hcol : fkColorCompatible s d P (exteriorSpinXor x y) := by
    intro e he
    simp only [exteriorSpinXor,hx e he,hy e he]
    exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (c ^^ b)) = (a ^^ c) by decide) _ _ _
  let f := fkClusterColorEquiv s d P ⟨exteriorSpinXor x y,hcol⟩
  let b := f i ^^ f j
  have he (a) (ha' : A a) : z b a = (y a ^^ f j) := by
    have hc' : (x a ^^ y a) = f (oddPart s d P a) := rfl
    unfold z b
    split
    next h' =>
      rw [← h',← hc']
      exact (show ∀ a b c : Bool, (a ^^ ((a ^^ b) ^^ c)) = (b ^^ c) by decide) _ _ _
    next h' =>
      rw [← ha'.resolve_left h',← hc']
      exact (show ∀ a b : Bool, (a ^^ false) = (b ^^ (a ^^ b)) by decide) _ _
  refine ⟨b,fun ht => (h b).2.2.2 ?_⟩
  rw [he _ (h b).1,he _ (h b).2.1,ht]

variable [Fintype E] [Fintype V] [DecidableEq V] (q : E → Bool)

/-- For a first graph of class (1,0), select two pairs independently of
the future donor. Every consistent sheet labeling must disagree at a
selected pair. Both endpoints lie in components of nonzero lifted class. -/
theorem liftException_two_contacts (hP : binaryIncidence s d (binaryBit ∘ P) = 0)
    (he : liftException s d p q P P) (hx : fkTwistCompatible s d p P x)
    (hπ : ∀ Q, binaryIncidence s d (binaryBit ∘ Q) = 0 → seamCharge Q q = 0 →
      ∀ c : R → Bool, fkTwistCompatible s d p Q (c ∘ π) → liftBit s d p Q Q = 0) :
    ∃ u v : Bool → V, (∀ b, carriesLift s d p q P x (oddPart s d P (u b)) ∧
      carriesLift s d p q P x (oddPart s d P (v b)) ∧ π (u b) = π (v b)) ∧
      ∀ y, fkTwistCompatible s d p P y → ∃ b, y (u b) ≠ y (v b) := by
  have hu := (liftBit_eq s d p hP le_rfl hx).symm.trans he.2.1
  obtain ⟨i,j,Q,hi,hj,hQ,hc,ha,hb,hij⟩ := two_lifted_parts s d p q P hP hu he.2.2
  have hn : ¬ ∃ c : R → Bool, fkTwistCompatible s d p Q (c ∘ π) := by
    rintro ⟨c,hc'⟩
    have hx' : fkTwistCompatible s d p Q x :=
      fun e h => hx e (Bool.le_iff_imp.mp (hQ e) h)
    exact one_ne_zero (ha.symm.trans
      ((liftBit_eq s d p hc le_rfl hx').symm.trans (hπ Q hc hb c hc')))
  have keep (k : OddPart s d P) (hk : k = i ∨ k = j) : carriesLift s d p q P x k :=
    hk.elim (fun e => e.symm ▸ hi) (fun e => e.symm ▸ hj)
  obtain ⟨u,v,h,h'⟩ := relative_contact s d p π hQ hij hx hn
  exact ⟨u,v,fun b => ⟨keep _ (h b).1,keep _ (h b).2.1,(h b).2.2⟩,h'⟩

end TFIMCKG
