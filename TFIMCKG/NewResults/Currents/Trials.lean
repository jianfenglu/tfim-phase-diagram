module

public import TFIMCKG.NewResults.Currents.Parts
public import TFIMCKG.NewResults.Currents.Hitting

/-!
# Joining the charged components

I.2.2, pp. 108–109, L4556–4568. Each trial uses one missed component
of the third family. The two spatial contacts only prescribe two rods.
It is opening these rods that allows the compatible color to propagate
between time labels.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {R E : Type} {M : ℕ} {s d : E → R} {Q : GraphFKEdge R E M → Bool}

variable {F : OddPart (graphFKSrc s) (graphFKDst d) Q → Prop}
  {p q : OddPart (graphFKSrc s) (graphFKDst d) Q → ZMod 2}

theorem HitsParts.marked {T : Finset R} (h : HitsParts (oddPart (graphFKSrc s) (graphFKDst d) Q) F T) :
    HitsMarked s d Q (F ∘ (oddPart (graphFKSrc s) (graphFKDst d) Q)) T := by
  intro x hx
  obtain ⟨y,hy,ht⟩ := h ((oddPart (graphFKSrc s) (graphFKDst d) Q) x) hx
  refine ⟨y,?_,ht,Quotient.exact hy.symm⟩
  exact (congrArg F hy.symm).mp hx

def ChargedContact {C : Type} (f : GraphFKVertex R M → C) (p q : C → ZMod 2) :=
  ∀ i j, p i * q j + q i * p j ≠ 0 → ∃ x y, f x = i ∧ f y = j ∧ x.1 = y.1

theorem ChargedContact.trials [DecidableEq R] {b : ℕ}
    (h : ChargedContact (oddPart (graphFKSrc s) (graphFKDst d) Q) p q)
    (ha : HasAvoider (oddPart (graphFKSrc s) (graphFKDst d) Q)
      (fun i => ∀ j, F j → p j * q i + q j * p i ≠ 0) b) :
    PairTrials s d Q (F ∘ (oddPart (graphFKSrc s) (graphFKDst d) Q)) b := by
  intro x y U hu
  let f := oddPart (graphFKSrc s) (graphFKDst d) Q
  by_cases hf : F (f x) ∧ F (f y)
  case neg =>
    exact ⟨∅,by simp,by simp,fun _ _ _ _ _ hx hy => (hf ⟨hx,hy⟩).elim⟩
  obtain ⟨i,hi,hu'⟩ := ha U hu
  obtain ⟨u,v,he,hv,h₁⟩ := h (f x) i (hi _ hf.1)
  obtain ⟨w,z,he',hz,h₂⟩ := h (f y) i (hi _ hf.2)
  refine ⟨{v.1,z.1},Finset.card_le_two,?_,fun ω hw a hq hc _ _ => ?_⟩
  · simp [Finset.disjoint_left, hu' v hv, hu' z hz]
  have hp {t t' : GraphFKVertex R M} (h : f t = f t') : a t = a t' :=
    fkIntrinsicConnected_color_eq hq (Quotient.exact h)
  calc
    a x = a u := hp he.symm
    _ = a v := hw.color_eq hc (by simp [h₁]) h₁
    _ = a z := hp (hv.trans hz.symm)
    _ = a w := hw.color_eq hc (by simp) h₂.symm
    _ = a y := hp he'

variable [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E]

theorem RodSuccess.neutral {g c : ℝ} (hc : RodSuccess g c) (hg : 0 < g) (J : E → ℝ)
    (h : ChargedContact (oddPart (graphFKSrc s) (graphFKDst d) Q) p q)
    (u : GraphFKEdge R E M → Bool) (hu : seamCharge Q u = 0)
    (hs : ChargeSelection (oddPart (graphFKSrc s) (graphFKDst d) Q) p q
      (fun i => partCharge (graphFKSrc s) (graphFKDst d) Q u i ≠ 0)) :
    let μ := supportWeight (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) Q
    c * (∑ ω, μ ω) ≤ orderedMeasuredEventMass μ
      (fun ω => supportNeutral (graphFKSrc s) (graphFKDst d) Q ω u) := by
  intro μ
  have hμ : ∀ ω, 0 ≤ μ ω := supportWeight_nonneg _ _ _ _
  obtain ⟨T,b,ht,hb,ha⟩ := hs
  have hj := hc.join hμ (supportWeight_temporalFloor s d M J hg Q)
    ht.marked hb (h.trials ha)
  exact hj.trans (orderedMeasuredEventMass_mono μ hμ fun ω hw =>
    supportNeutral_of_partCharge _ _ Q u hu ω hw)

theorem RodSuccess.supportSpan {g c : ℝ} (hc : RodSuccess g c) (hg : 0 < g)
    (J : E → ℝ) (u v : GraphFKEdge R E M → Bool)
    (h : ∀ Q, binaryIncidence (graphFKSrc s) (graphFKDst d) (binaryBit ∘ Q) = 0 →
      ChargedContact (oddPart (graphFKSrc s) (graphFKDst d) Q)
        (partCharge (graphFKSrc s) (graphFKDst d) Q u)
        (partCharge (graphFKSrc s) (graphFKDst d) Q v)) :
    SupportSpan (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) u v c := by
  intro Q hQ hu hv
  let f := oddPart (graphFKSrc s) (graphFKDst d) Q
  let P := partCharge (graphFKSrc s) (graphFKDst d) Q
  let μ := supportWeight (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) Q
  have hμ : ∀ ω, 0 ≤ μ ω := supportWeight_nonneg _ _ _ _
  have hs : Function.Surjective f := fun i => Quotient.exists_rep i
  have ha := hc.neutral hg J (h Q hQ)
  rcases exists_chargeSelection hs (P u) (P v) with h₁|h₂|h₃
  · exact (ha u hu h₁).trans (orderedMeasuredEventMass_mono μ hμ fun _ hw => .inl hw)
  · exact (ha v hv h₂).trans (orderedMeasuredEventMass_mono μ hμ fun _ hw => .inr (.inl hw))
  · let w e := u e ^^ v e
    have hw : seamCharge Q w = 0 := by unfold w; rw [seamCharge_xor,hu,hv,add_zero]
    have he : (fun i => P u i + P v i ≠ 0) = (fun i => P w i ≠ 0) := by
      funext i
      simp only [P,partCharge,w,seamCharge_xor]
    rw [he] at h₃
    exact (ha w hw h₃).trans (orderedMeasuredEventMass_mono μ hμ fun _ ht => .inr (.inr ht))

end TFIMCKG
