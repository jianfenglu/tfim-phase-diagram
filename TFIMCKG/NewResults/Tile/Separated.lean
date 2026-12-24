module

public import TFIMCKG.NewResults.Tile.Weights

/-!
# The separated-port comparator and the ring denominator

Appendix J.6.2, L5188–5198. Keep the actual high-temperature
partition in each comparison. One extra free partition per tile
accounts for its independent donor.
-/

@[expose] public noncomputable section
namespace TFIMCKG
namespace FourTiles
open Finset
open scoped Classical

variable {V E I : Type} [Fintype E] [Fintype I]
  (s d : E → V) (p q : I → V) (J : E → ℝ) (c : I → ℝ)

def total := ∑ Q, cycleMass (src s q) (dst d p) (coupling J c) Q

def splitWeight (X : Fin 4 → I → Bool) (i : Fin 4) :=
  let H := simonSourceSum s d (Real.tanh ∘ J)
  H (outgoing q X i) * H (incoming p X i) / H 0

def separated :=
  ∑ X, jointWeight c X * ∏ i, splitWeight s d p q J X i

omit [Fintype I] in
private theorem prod_div (f : Fin 4 → ℝ) (z : ℝ) :
    (∏ i, f i) / z^4 = ∏ i, f i / z := by
  rw [prod_div_distrib]
  simp

theorem total_normalized :
    total s d p q J c / (simonSourceSum s d (Real.tanh ∘ J) 0)^4 =
      ∑ X, jointWeight c X * ∏ i, tileCorrelation s d J (jointSource p q X i) := by
  rw [total,sum_cycleMass_eq,sum_div]
  refine sum_congr rfl fun X _ => ?_
  rw [configurationWeight,mul_div_assoc,prod_div]
  rfl

theorem separated_normalized :
    separated s d p q J c / (simonSourceSum s d (Real.tanh ∘ J) 0)^4 =
      ∑ X, jointWeight c X * ∏ i,
        tileCorrelation s d J (incoming p X i) * tileCorrelation s d J (outgoing q X i) := by
  rw [separated,sum_div]
  refine sum_congr rfl fun X _ => ?_
  rw [mul_div_assoc,prod_div]
  refine congrArg _ (prod_congr rfl fun i _ => ?_)
  dsimp only [splitWeight,tileCorrelation]
  ring

variable {J c} [Fintype V]

omit [Fintype I] in
private theorem mass_pos [inst : DecidableEq E] :
    0 < ∑ P, cycleMass s d J P := by
  rw [Subsingleton.elim inst (fun a b => Classical.propDecidable (a = b))]
  exact sum_cycleMass_pos s d J

theorem total_pos : 0 < total s d p q J c :=
  mass_pos (src s q) (dst d p)

omit [Fintype I] in
theorem neutral_pos : 0 < simonSourceSum s d (Real.tanh ∘ J) 0 :=
  (sum_cycleMass_pos s d J).trans_eq (sum_cycleMass_eq_source s d J)

theorem splitWeight_nonneg (hJ : 0 ≤ J) (X : Fin 4 → I → Bool) (i : Fin 4) :
    0 ≤ splitWeight s d p q J X i :=
  div_nonneg (mul_nonneg (simonSourceSum_tanh_nonneg _ _ hJ _)
    (simonSourceSum_tanh_nonneg _ _ hJ _)) (neutral_pos s d).le

/-- Reflection and source switching compare the three raw weights
separately at every joint pattern, including the odd sector. -/
theorem compare_weights (hJ : 0 ≤ J) {r : Equiv.Perm V} {R : V → Prop}
    (h : TileMirror s d J r R) (q' : I → V)
    (hp : ∀ i, ¬ R (p i)) (hq : ∀ i, ¬ R (q i)) (hr : ∀ i, r (q i) = q' i)
    (X : Fin 4 → I → Bool) (i : Fin 4) :
    splitWeight s d p q J X i ≤ tileWeight s d p q' J X i ∧
    tileWeight s d p q' J X i ≤ tileWeight s d p q J X i := by
  obtain ⟨hl,hs⟩ := h.ports s d hJ p q q' hp hq hr (X ((finRotate 4).symm i)) (X i)
  exact ⟨(div_le_iff₀' (neutral_pos s d)).mpr hs,hl⟩

theorem compare_rings (hJ : 0 ≤ J) (hc : 0 ≤ c) {r : Equiv.Perm V} {R : V → Prop}
    (h : TileMirror s d J r R) (q' : I → V)
    (hp : ∀ i, ¬ R (p i)) (hq : ∀ i, ¬ R (q i)) (hr : ∀ i, r (q i) = q' i) :
    separated s d p q J c ≤ total s d p q' J c ∧
    total s d p q' J c ≤ total s d p q J c ∧
    ∀ j, oddWeight s d p q' J c j ≤ oddWeight s d p q J c j := by
  have ht := compare_weights s d p q hJ h q' hp hq hr
  have hw (X : Fin 4 → I → Bool) :
      configurationWeight s d p q' J c X ≤ configurationWeight s d p q J c X :=
    mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => tileWeight_nonneg s d p q' X hJ i)
      (fun i _ => (ht X i).2)) (jointWeight_nonneg X hc)
  unfold total
  rw [sum_cycleMass_eq,sum_cycleMass_eq]
  refine ⟨sum_le_sum fun X _ => ?_,sum_le_sum fun X _ => hw X,fun j => ?_⟩
  · exact mul_le_mul_of_nonneg_left (prod_le_prod₀
      (fun i _ => splitWeight_nonneg s d p q hJ X i) (fun i _ => (ht X i).1))
      (jointWeight_nonneg X hc)
  rw [oddWeight_eq,oddWeight_eq]
  refine sum_le_sum fun X _ => ?_
  split
  · exact hw X
  exact le_rfl
end FourTiles

end TFIMCKG
