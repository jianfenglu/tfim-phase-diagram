module

public import TFIMCKG.NewResults.Currents.Promotion

/-!
# Charging starts of time segments

Read a vertical circle in its linear order, without the wrap bond.
The slot zero is free. Every other start forces a missing vertical
mark. The total price per rod is at most 1 + 4g, independent of the
number of time slots. For two different starts we can charge both.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {R E : Type} {M : ℕ} {g : ℝ}

def segmentStart (x : GraphFKVertex R M) (ω : GraphFKEdge R E M → Bool) :=
  x.2 = 0 ∨ ω (.inr (x.1,x.2-1)) = false

def segmentPrice (g : ℝ) (t : Fin (M+1)) :=
  (if t = 0 then 1 else 0) + 4*g / (↑(M+1:ℕ):ℝ)

theorem segmentPrice_nonneg (hg : 0 ≤ g) (t : Fin (M+1)) : 0 ≤ segmentPrice g t := by
  unfold segmentPrice
  split <;> positivity

theorem sum_segmentPrice (g : ℝ) (M : ℕ) :
    (∑ t : Fin (M+1), segmentPrice g t) = 1 + 4*g := by
  simp only [segmentPrice, Finset.sum_add_distrib, Fintype.sum_ite_eq', Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem offRods.segmentStart {S : Finset R} {x : GraphFKVertex R M} (hx : x.1 ∉ S) :
    offRods S (TFIMCKG.segmentStart (E := E) x) := by
  intro r hr t ω b
  have hn : (Sum.inr (x.1,x.2-1) : GraphFKEdge R E M) ≠ Sum.inr (r,t) := by
    intro h
    have he : x.1 = r := congrArg Prod.fst (Sum.inr.inj h)
    exact hx (he.symm ▸ hr)
  rw [Subsingleton.elim (fun a b : GraphFKEdge R E M => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (GraphFKEdge R E M))]
  simp only [TFIMCKG.segmentStart, Function.update_of_ne hn]

theorem segmentStart_other {x y : GraphFKVertex R M} (h : x ≠ y) :
    orderedFKDoesNotRead (segmentStart (E := E) x) (.inr (y.1,y.2-1)) := by
  intro ω b
  have hn : (Sum.inr (x.1,x.2-1) : GraphFKEdge R E M) ≠ Sum.inr (y.1,y.2-1) := by
    intro he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Sum.inr.inj he)
    exact h (Prod.ext h₁ (sub_left_inj.mp h₂))
  rw [Subsingleton.elim (fun a b : GraphFKEdge R E M => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (GraphFKEdge R E M))]
  simp only [segmentStart, Function.update_of_ne hn]

variable [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E]
    {μ : (GraphFKEdge R E M → Bool) → ℝ}

theorem TemporalFloor.start (hμ : ∀ ω, 0 ≤ μ ω) (hf : TemporalFloor μ g)
    (hg : 0 ≤ g) (x : GraphFKVertex R M) (A : (GraphFKEdge R E M → Bool) → Prop)
    (ha : orderedFKDoesNotRead A (.inr (x.1,x.2-1))) :
    orderedMeasuredEventMass μ (fun ω => A ω ∧ segmentStart x ω) ≤
      segmentPrice g x.2 * orderedMeasuredEventMass μ A := by
  have hw := orderedMeasuredEventMass_nonneg μ hμ A
  by_cases h : x.2 = 0
  · simp only [segmentStart,h,true_or,and_true,segmentPrice,ite_true]
    exact le_mul_of_one_le_left hw (le_add_of_nonneg_right (by positivity))
  simp only [segmentStart,h,false_or,segmentPrice,ite_false,zero_add]
  refine (hf.closed _ _ ha).trans (mul_le_mul_of_nonneg_right ?_ hw)
  rw [mul_div_assoc]
  linarith only [Real.add_one_le_exp (-4*(g / (↑(M+1:ℕ):ℝ)))]

theorem TemporalFloor.start_pair (hμ : ∀ ω, 0 ≤ μ ω) (hf : TemporalFloor μ g)
    (hg : 0 ≤ g) {x y : GraphFKVertex R M} (h : x ≠ y) :
    orderedMeasuredEventMass μ (fun ω => segmentStart x ω ∧ segmentStart y ω) ≤
      segmentPrice g y.2 * (segmentPrice g x.2 * ∑ ω, μ ω) := by
  refine (hf.start hμ hg y (segmentStart x) (segmentStart_other h)).trans
    (mul_le_mul_of_nonneg_left ?_ (segmentPrice_nonneg hg _))
  simpa only [orderedMeasuredEventMass,true_and,ite_true] using
    hf.start hμ hg x (fun _ => True) (fun _ _ => Iff.rfl)

/-- The union bound pays for starts at the two selected rods. It does
not pay for all time labels at unit cost. -/
theorem TemporalFloor.failure_le (hμ : ∀ ω, 0 ≤ μ ω) (hf : TemporalFloor μ g)
    (hg : 0 ≤ g) (T : Finset R) (b n : ℕ) (hn : 2 + 2*n ≤ b)
    (B : (GraphFKEdge R E M → Bool) → Prop)
    (D : GraphFKVertex R M → GraphFKVertex R M → (GraphFKEdge R E M → Bool) → Prop)
    (ht : ∀ x y, ∀ U : Finset R, U.card < b →
      ∃ S : Finset R, S.card ≤ 2 ∧ Disjoint S U ∧ ∀ ω, allVertical S ω → D x y ω)
    (hx : ∀ ω, ¬ B ω → ∃ x y : GraphFKVertex R M, x.1 ∈ T ∧ y.1 ∈ T ∧ x ≠ y ∧
      segmentStart x ω ∧ segmentStart y ω ∧ ¬D x y ω) :
    orderedMeasuredEventMass μ (fun ω => ¬B ω) ≤
      (T.card * (1+4*g))^2 * (1 - Real.exp (-4*g)^2)^n * (∑ ω, μ ω) := by
  let I : Finset (GraphFKVertex R M) := T ×ˢ Finset.univ
  let P (xy : GraphFKVertex R M × GraphFKVertex R M) (ω) :=
    xy.1 ≠ xy.2 ∧ (segmentStart xy.1 ω ∧ segmentStart xy.2 ω) ∧ ¬D xy.1 xy.2 ω
  have hw (ω) (h : ¬B ω) : ∃ xy ∈ I ×ˢ I, P xy ω := by
    obtain ⟨x,y,hx,hy,hne,hs⟩ := hx ω h
    exact ⟨(x,y),by simp [I,hx,hy],hne,⟨hs.1,hs.2.1⟩,hs.2.2⟩
  refine (orderedMeasuredEventMass_mono μ hμ hw).trans
    ((orderedMeasuredEventMass_finset_union_le μ hμ _ P).trans ?_)
  let ρ := (1 - Real.exp (-4*g)^2)^n
  have hρ : 0 ≤ ρ := pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith : -4*g ≤ 0)))) _
  have hm : 0 ≤ ∑ ω, μ ω := Finset.sum_nonneg fun ω _ => hμ _
  let p (x : GraphFKVertex R M) := segmentPrice g x.2
  have hpair (xy : GraphFKVertex R M × GraphFKVertex R M) :
      orderedMeasuredEventMass μ (P xy) ≤ ρ * (p xy.2 * (p xy.1 * ∑ ω, μ ω)) := by
    rcases xy with ⟨x,y⟩
    by_cases he : x = y
    · simpa [orderedMeasuredEventMass,P,he] using mul_nonneg hρ
        (mul_nonneg (segmentPrice_nonneg hg y.2) (mul_nonneg (segmentPrice_nonneg hg y.2) hm))
    let U := ({x.1,y.1} : Finset R)
    have hu : U.card + 2*n ≤ b := by
      have he' : U.card ≤ 2 := Finset.card_le_two
      omega
    have ha (S : Finset R) (hs : Disjoint S U) :
        offRods S (fun ω => segmentStart (E := E) x ω ∧ segmentStart y ω) :=
      (offRods.segmentStart (Finset.disjoint_right.mp hs (by simp [U]))).and
        (offRods.segmentStart (Finset.disjoint_right.mp hs (by simp [U])))
    refine (orderedMeasuredEventMass_mono μ hμ (fun ω h => h.2)).trans ?_
    exact (hf.trials hμ hg b _ (ht x y) n _ hu _ ha).trans
      (mul_le_mul_of_nonneg_left (hf.start_pair hμ hg he) hρ)
  have hp : (∑ x ∈ I, p x) = T.card * (1+4*g) := by
    rw [Finset.sum_product]
    simp only [p,sum_segmentPrice,Finset.sum_const,nsmul_eq_mul]
  refine (Finset.sum_le_sum fun xy _ => hpair xy).trans_eq ?_
  rw [Finset.sum_product]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hp]
  unfold ρ
  ring

end TFIMCKG
