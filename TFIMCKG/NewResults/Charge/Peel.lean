module

public import TFIMCKG.NewResults.Charge.Root
public import TFIMCKG.CriticalSimonLiebFinite

/-!
# The cycle law after revealing a rooted component

Appendix I.6.1, p. 115, L4749–4753. On a fixed root component the
remaining edges have the original cycle law with all incident couplings
set to zero. We keep both sums unnormalized, including zero-weight atoms.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {V E : Type} (s d : E → V) (J : E → ℝ) (x : V) (P : E → Bool)

/-- Couplings after revealing the component of `x` with occupied edges `P`. -/
def afterRoot := simonInsideWeight s d {y | oddPart s d P y ≠ oddPart s d P x} J

theorem afterRoot_nonneg (hJ : 0 ≤ J) : 0 ≤ afterRoot s d J x P := by
  intro e
  unfold afterRoot simonInsideWeight
  split
  · exact hJ e
  · exact le_rfl

theorem afterRoot_le (hJ : 0 ≤ J) : afterRoot s d J x P ≤ J := by
  intro e
  unfold afterRoot simonInsideWeight
  split
  · exact le_rfl
  · exact hJ e

variable [Fintype E]

theorem coupling_ne_zero_of_cycleMass_ne_zero (hP : cycleMass s d J P ≠ 0)
    {e : E} (he : P e = true) : J e ≠ 0 := by
  intro hz
  apply hP
  rw [cycleMass_eq]
  split
  · exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he,hz])
  · rfl

theorem rootEdges_xor_of_cycleMass_ne_zero (hP : rootEdges s d P x = P) {R : E → Bool}
    (hR : cycleMass s d (afterRoot s d J x P) R ≠ 0) :
    rootEdges s d (exteriorSpinXor P R) x = P := by
  refine rootEdges_xor s d x hP (fun e he => ?_)
  have h := coupling_ne_zero_of_cycleMass_ne_zero s d _ R hR he
  by_contra hn
  exact h (by simp only [afterRoot,simonInsideWeight,Set.mem_ofPred_eq,hn,↓reduceIte])

theorem cycleMass_rootEdges (Q : E → Bool) :
    let A := rootEdges s d Q x
    cycleMass s d J Q = cycleMass s d J A *
      cycleMass s d (afterRoot s d J x A) (exteriorSpinXor A Q) := by
  dsimp only
  rw [cycleMass_eq,cycleMass_eq,cycleMass_eq,binaryIncidence_xor]
  by_cases hp : binaryIncidence s d (binaryBit ∘ rootEdges s d Q x) = 0
  · rw [hp, zero_add]
    by_cases hq : binaryIncidence s d (binaryBit ∘ Q) = 0
    · simp only [hq,↓reduceIte,← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [xor_rootEdges_eq]
      by_cases he : oddPart s d Q (s e) = oddPart s d Q x
      · simp [rootEdges,partEdges,he]
      · cases h : Q e
        · simp [rootEdges,partEdges,h]
        · have hd : oddPart s d Q (d e) ≠ oddPart s d Q x :=
            fun h' => he ((oddPart_edge s d Q h).trans h')
          simp only [afterRoot,simonInsideWeight,Set.mem_ofPred_eq,ne_eq,oddPart_rootEdges,
            he,hd,not_false_eq_true,and_self,↓reduceIte]
          simp [rootEdges,partEdges,he]
    · simp [hq]
  · have hq : binaryIncidence s d (binaryBit ∘ Q) ≠ 0 :=
      fun h => hp (partEdges_cycle s d Q h _)
    simp [hp,hq]

variable [Fintype V] (p : E → Bool) (f : ℕ → ℝ)

/-- Unnormalized integral of a function of the number of charged components. -/
def chargeSum := ∑ Q, f (chargedCount s d Q p) * cycleMass s d J Q

private theorem chargeSum_root_atom (hP : rootEdges s d P x = P) :
    (∑ Q, if rootEdges s d Q x = P then f (chargedCount s d Q p) * cycleMass s d J Q else 0) =
      cycleMass s d J P * chargeSum s d (afterRoot s d J x P) p
        (fun n => f ((if seamCharge P p ≠ 0 then 1 else 0) + n)) := by
  have hi : Function.Involutive (exteriorSpinXor P) := by
    intro R
    funext e
    simp [exteriorSpinXor]
  rw [chargeSum,Finset.mul_sum]
  refine Fintype.sum_equiv (hi.toPerm _) _ _ fun Q => ?_
  rw [show (hi.toPerm _) Q = exteriorSpinXor P Q from rfl]
  split
  next h =>
    subst P
    rw [chargedCount_rootEdges s d Q x p,cycleMass_rootEdges s d J x Q,mul_left_comm]
  next h =>
    have hz : cycleMass s d (afterRoot s d J x P) (exteriorSpinXor P Q) = 0 := by
      by_contra hn
      have he := rootEdges_xor_of_cycleMass_ne_zero s d J x P hP hn
      rw [hi Q] at he
      exact h he
    rw [hz,mul_zero,mul_zero]

/-- Decompose every observable over the complete list of possible root components. -/
theorem chargeSum_root :
    chargeSum s d J p f =
      ∑ P : E → Bool, if rootEdges s d P x = P then
        cycleMass s d J P * chargeSum s d (afterRoot s d J x P) p
          (fun n => f ((if seamCharge P p ≠ 0 then 1 else 0) + n))
        else 0 := by
  trans ∑ P : E → Bool, ∑ Q, if rootEdges s d Q x = P then
    f (chargedCount s d Q p) * cycleMass s d J Q else 0
  · rw [Finset.sum_comm]
    simp [chargeSum]
  · refine Finset.sum_congr rfl fun P _ => ?_
    split
    next h => exact chargeSum_root_atom s d J x P p f h
    next h =>
      refine Finset.sum_eq_zero fun Q _ => ?_
      split
      next he => exact (h (he ▸ rootEdges_idem s d Q x)).elim
      rfl

end TFIMCKG
