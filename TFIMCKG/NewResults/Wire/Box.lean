module

public import TFIMCKG.NewResults.Wire.Force
public import TFIMCKG.NewResults.Local.Shell

/-!
# Uniform wiring with an exterior test

Appendix J.9.2, pp. 139–140, L5379–5381. First use the parity
coordinate for the spatial bridges. Then use the independent
reserve for the rods. The test may inspect every exterior label,
including every crossing port.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Wire
open scoped Classical

variable {R E : Type} {M : ℕ} {D : Finset R} {S : Finset E}

/-- All required copies are in the actual donor support. -/
def Filled (D : Finset R) (S : Finset E) (U : GraphFKEdge R E M → Bool) : Prop :=
  allVertical D U ∧ ∀ e ∈ S, bridged e U

private theorem success {X : Type} [Fintype X] {w : X → ℝ} {H F : X → Prop} {a : ℝ}
    (h : orderedMeasuredEventMass w (fun t => H t ∧ ¬ F t) ≤
      (1-a) * orderedMeasuredEventMass w H) :
    a * orderedMeasuredEventMass w H ≤ orderedMeasuredEventMass w (fun t => H t ∧ F t) := by
  linarith only [h,orderedMeasuredEventMass_split w H F]

private theorem off {A : (GraphFKEdge R E M → Bool) → Prop}
    (ha : ∀ P Q, Same D S P Q → A P → A Q) (Q) :
    offRods D (fun ω => A (Q ⊔ ω)) := by
  intro r hr t ω b
  have h : Same D S (Q ⊔ @Function.update _ _ (fun a b => Classical.propDecidable (a = b)) ω (.inr (r,t)) b) (Q ⊔ ω) := by
    refine ⟨fun e _ u => ?_,fun a ha u => ?_⟩
    · simp
    have hn : a ≠ r := fun h => ha (h.symm ▸ hr)
    simp [hn]
  exact ⟨ha _ _ h,ha _ _ h.symm⟩

variable [Fintype R] [Fintype E] {K g : ℝ} (s d : E → R) {J : E → ℝ}
  {A B : (GraphFKEdge R E M → Bool) → Prop}

private theorem filled_reserve (hg : 0 < g)
    (ha : ∀ P Q, Same D S P Q → A P → A Q)
    (Q : GraphFKEdge R E M → Bool) (hG : ∀ e ∈ S, bridged e Q) :
    let ν := reserveWeight (graphFKCoupling (V := R) M J g)
    Real.exp (-4*g) ^ D.card * orderedMeasuredEventMass ν (fun ω => A (Q ⊔ ω)) ≤
      orderedMeasuredEventMass ν (fun ω => A (Q ⊔ ω) ∧ Filled D S (Q ⊔ ω)) := by
  intro ν
  refine ((reserveWeight_temporalFloor hg M J).batch D _ (off ha Q)).trans
    (orderedMeasuredEventMass_mono _ (reserveWeight_nonneg _) ?_)
  intro ω h
  refine ⟨h.1,fun r hr t => ?_,?_⟩
  · exact Bool.le_iff_imp.mp ((show ω ≤ Q ⊔ ω from le_sup_right) _) (h.2 r hr t)
  intro e he
  obtain ⟨t,ht⟩ := hG e he
  exact ⟨t,Bool.le_iff_imp.mp ((show Q ≤ Q ⊔ ω from le_sup_left) _) ht⟩

private theorem donor_trial {V L : Type} [Fintype L] [inst : DecidableEq L] (a b : L → V)
    {J : L → ℝ} (hj : 0 ≤ J) {A F G : (L → Bool) → Prop} {p q : ℝ} (hq : 0 ≤ q)
    (hp : ∀ ω, p * orderedMeasuredEventMass (cycleMass a b J) (fun Q => A (Q ⊔ ω)) ≤
      orderedMeasuredEventMass (cycleMass a b J) (fun Q => A (Q ⊔ ω) ∧ G Q))
    (ht : ∀ Q, G Q → q * orderedMeasuredEventMass (reserveWeight J) (fun ω => A (Q ⊔ ω)) ≤
      orderedMeasuredEventMass (reserveWeight J) (fun ω => A (Q ⊔ ω) ∧ F (Q ⊔ ω))) :
    p*q * donorMass a b J A ≤ donorMass a b J (fun U => A U ∧ F U) := by
  rw [Subsingleton.elim inst (fun a b : L => Classical.propDecidable (a = b))] at hp ht
  let _ : DecidableEq L := fun a b => Classical.propDecidable (a = b)
  have hw := jointDonorWeight_nonneg a b J hj
  rw [donorMass_eq_joint,donorMass_eq_joint,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun t _ => hw t)
  exact success (w := jointDonorWeight a b J) (a := p*q)
    (H := fun t => A (t.1 ⊔ t.2)) (F := fun t => F (t.1 ⊔ t.2))
    (orderedMeasuredEventMass_trial (A := fun Q ω => A (Q ⊔ ω))
      (B := fun Q ω => F (Q ⊔ ω)) (G := G) (cycleMass_nonneg a b J hj)
      (reserveWeight_nonneg J) hq hp (fun Q _ => ht Q))

/-- Uniformly over all exterior events, even if they have zero mass. -/
theorem conditional (hM : 1 ≤ M) (hJ : 0 ≤ J) (hg : 0 < g) (hK : 0 < K)
    (hs : ∀ e ∈ S, s e ∈ D ∧ d e ∈ D ∧ s e ≠ d e ∧ J e = K)
    (ha : ∀ P Q, Same D S P Q → A P → A Q) :
    let μ := donorMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    price K g ^ S.card * Real.exp (-4*g) ^ D.card * μ A ≤
      μ (fun U => A U ∧ Filled D S U) := by
  intro μ
  refine donor_trial (graphFKSrc s) (graphFKDst d) (J := graphFKCoupling M J g)
    (A := A) (F := Filled D S) (G := fun Q => ∀ e ∈ S, bridged e Q)
    (p := price K g ^ S.card) (q := Real.exp (-4*g) ^ D.card)
    (graphFKCoupling_nonneg M J g hg hJ) (by positivity) ?_ ?_
  · intro ω
    exact force_bonds s d hM hJ hg hK hs (A := fun Q => A (Q ⊔ ω))
      (fun _ _ h => ha _ _ (h.sup_right ω))
  · exact filled_reserve (J := J) hg ha

/-- Wire a box on any input event. Only the implication to the output
event needs to be checked, with no measurability requirement on the input. -/
theorem wire (hM : 1 ≤ M) (hJ : 0 ≤ J) (hg : 0 < g) (hK : 0 < K)
    (hs : ∀ e ∈ S, s e ∈ D ∧ d e ∈ D ∧ s e ≠ d e ∧ J e = K)
    (hb : ∀ P Q, A P → Same D S P Q → Filled D S Q → B Q) :
    let μ := donorMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    price K g ^ S.card * Real.exp (-4*g) ^ D.card * μ A ≤ μ B := by
  intro μ
  let C (Q) := ∃ P, A P ∧ Same D S P Q
  have hj := graphFKCoupling_nonneg (V := R) M J g hg hJ
  have h : μ A ≤ μ C := donorMass_mono _ _ hj (fun P hp => ⟨P,hp,.refl _⟩)
  have hw := conditional s d hM hJ hg hK hs (A := C)
    (by rintro _ _ h ⟨P,hp,h'⟩; exact ⟨P,hp,h'.trans h⟩)
  have := price_pos hK g
  refine ((mul_le_mul_of_nonneg_left h (by positivity)).trans hw).trans ?_
  exact donorMass_mono _ _ hj (by rintro Q ⟨⟨P,hp,h⟩,hf⟩; exact hb P Q hp h hf)

end TFIMCKG.Wire
