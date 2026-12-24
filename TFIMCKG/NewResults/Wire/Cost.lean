module

public import TFIMCKG.NewResults.Local.Reserve
import TFIMCKG.NewResults.Slab.Scale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A mesh-independent cost for inserting two bridges

Appendix J.9.2, pp. 139–140, L5379–5381. An empty bond can receive
a bridge in each of two disjoint time windows. The time choices can
be recovered from the image. The number of choices compensates the
two small spatial factors.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Wire
open scoped Classical

/-- An injection may reuse outputs from the part already satisfying the test. -/
theorem insert_bound {X I : Type} [Fintype X] [Fintype I]
    {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) {A S B : X → Prop}
    (keep : ∀ x, A x → S x → B x) (F : I × X → X)
    (ok : ∀ u, A u.2 → ¬ S u.2 → B (F u))
    (inj : Set.InjOn F {u | A u.2 ∧ ¬ S u.2}) {a c : ℝ}
    (cost : ∀ u, A u.2 → ¬ S u.2 → c * μ u.2 ≤ μ (F u))
    (ha : 0 ≤ a) (hc : a ≤ Fintype.card I * c) :
    a / (1 + a) * orderedMeasuredEventMass μ A ≤ orderedMeasuredEventMass μ B := by
  have h := orderedMeasuredEventMass_mono μ hμ
    (A := fun x => A x ∧ S x) (B := B) (fun x hx => keep x hx.1 hx.2)
  have h' : a * orderedMeasuredEventMass μ (fun x => A x ∧ ¬ S x) ≤
      orderedMeasuredEventMass μ B := by
    refine (mul_le_mul_of_nonneg_right hc (orderedMeasuredEventMass_nonneg μ hμ _)).trans ?_
    rw [mul_assoc,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    simp only [orderedMeasuredEventMass,Finset.mul_sum,mul_ite,mul_zero]
    rw [← Fintype.sum_prod_type (f := fun u : I × X =>
        if A u.2 ∧ ¬S u.2 then c * μ u.2 else 0),← Finset.sum_filter]
    refine Finset.sum_le_sum_of_injOn F ?_ (Finset.subset_univ _) ?_
      (fun y _ _ => ite_nonneg (hμ y) le_rfl)
    · exact inj.mono fun _ hx => (Finset.mem_filter.mp hx).2
    intro u hu
    obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hu).2
    rw [ite_eq_left (ok u h1 h2)]
    exact cost u h1 h2
  rw [orderedMeasuredEventMass_split _ A S,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < 1+a)]
  linarith only [mul_le_mul_of_nonneg_left h ha,h']

abbrev Times (M : ℕ) := Fin ((M+1)/2) × Fin ((M+1)/2)

def gain (K g : ℝ) := Real.exp (-4*g) * (K / Real.cosh K / 3)^2

def price (K g : ℝ) := gain K g / (1 + gain K g)

theorem gain_pos {K : ℝ} (hK : 0 < K) (g : ℝ) : 0 < gain K g :=
  mul_pos (Real.exp_pos _) (pow_pos (div_pos (div_pos hK (Real.cosh_pos _)) (by norm_num)) _)

theorem price_pos {K : ℝ} (hK : 0 < K) (g : ℝ) : 0 < price K g :=
  div_pos (gain_pos hK g) (by have := gain_pos hK g; positivity)

theorem gain_le {M : ℕ} (hM : 1 ≤ M) {K : ℝ} (hK : 0 < K) (g : ℝ) :
    gain K g ≤ Fintype.card (Times M) *
      (Real.exp (-4*g) * Real.tanh (K/(↑(M+1:ℕ):ℝ))^2) := by
  have hl := slabJumpRate_lower M (show 0 < K/2 by positivity)
  rw [slabJumpRate,show 2 * (K/2) = K by ring,
    show 2 * (K/2/(↑(M+1:ℕ):ℝ)) = K/(↑(M+1:ℕ):ℝ) by ring] at hl
  have hn : (↑(M+1:ℕ):ℝ) ≤ 3 * (↑((M+1)/2:ℕ):ℝ) := by exact_mod_cast (by omega :
    M+1 ≤ 3 * ((M+1)/2))
  have ht : 0 ≤ Real.tanh (K/(↑(M+1:ℕ):ℝ)) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le
  have hd := hl.trans (mul_le_mul_of_nonneg_right hn ht)
  simp only [Times,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,gain]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ K/Real.cosh K/3 from
      div_nonneg (div_nonneg hK.le (Real.cosh_pos _).le) (by norm_num))
      (show K/Real.cosh K/3 ≤ (↑((M+1)/2:ℕ):ℝ) * Real.tanh (K/(↑(M+1:ℕ):ℝ)) by
        linarith only [hd]) 2) (Real.exp_pos (-4*g)).le).trans_eq ?_
  ring

end TFIMCKG.Wire
