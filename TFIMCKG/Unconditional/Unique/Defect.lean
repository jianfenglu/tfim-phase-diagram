module

public import TFIMCKG.Unconditional.Unique.Bands

/-!
# Probability of a defective temporal block

The endpoint cells and the time-zero cell must contain no deaths.
All other cells may contain one death on each of the chosen rods.
The bound works on the original graph or any vertex quotient.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Unique
open scoped Classical

section Union
variable {E V I : Type} [Fintype E] [Fintype V]
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
include hJ

private theorem some_le (S : Finset I) (P : I → (E → Bool) → Prop) {b : ℝ}
    (hb : ∀ i ∈ S, fkFreeAverage s d J (fun ω => if P i ω then 1 else 0) ≤ b) :
    fkFreeAverage s d J (fun ω => @ite ℝ (∃ i ∈ S, P i ω) (Classical.propDecidable _) 1 0) ≤ S.card * b := by
  refine (orderedFKFreeAverage_exists_le_sum s d J hJ S P).trans ?_
  exact (Finset.sum_le_sum hb).trans_eq (by simp)

private theorem either_le (P Q : (E → Bool) → Prop) {a b : ℝ}
    (ha : fkFreeAverage s d J (fun ω => if P ω then 1 else 0) ≤ a)
    (hb : fkFreeAverage s d J (fun ω => if Q ω then 1 else 0) ≤ b) :
    fkFreeAverage s d J (fun ω => @ite ℝ (P ω ∨ Q ω) (Classical.propDecidable _) 1 0) ≤ a + b := by
  refine le_trans ?_ (add_le_add ha hb)
  unfold fkFreeAverage
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (fkFreePartition_pos s d J hJ).le
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (fkFreeBondMarginal_nonneg s d J hJ ω)
  by_cases hp : P ω <;> by_cases hq : Q ω <;> norm_num [hp, hq]

end Union

variable {V W E T : Type} [Fintype W] [Fintype E] [Fintype T] {M n w : ℕ}

def bad [Fintype V] (f : V → W) (n a b : ℕ) (ω : GraphFKEdge W E M → Bool) : Prop :=
  ∃ x ∈ (Finset.univ : Finset V),
    (∃ j ∈ ({0, a, b} : Finset ℕ), ∃ i ∈ band M n j, ω (.inr (f x, i)) = false) ∨
    ∃ j ∈ Finset.range (2^n), twice (fun i => ω (.inr (f x, i)) = false) n j

section Graph
variable (s d : GraphFKEdge W E M → T) (J : E → ℝ) (g : ℝ)
  (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g)

include hJ hg

private theorem marks_le (S : Finset (GraphFKEdge W E M)) :
    fkFreeAverage s d (graphFKCoupling M J g)
      (fun ω => if orderedFKPrescribedMarks S orderedFKMeshMarkBit ω then 1 else 0) ≤
      ∏ e ∈ S, orderedFKMeshMarkRate J g e / ((M:ℝ)+1) := by
  let U := graphFKCoupling (V:=W) M J g
  have hU := graphFKCoupling_nonneg (V:=W) M J g hg hJ
  have h := orderedFKEventMass_mixedMarks_le s d U hU (fun _ => True) S
    orderedFKMeshMarkBit (fun _ _ _ _ => Iff.rfl)
  simp only [true_and, show orderedFKEventMass s d U (fun _ => True) = fkFreePartition s d U by
    simp [orderedFKEventMass, fkFreePartition]] at h
  rw [orderedFKFreeAverage_indicator_eq_mass, div_le_iff₀ (fkFreePartition_pos s d U hU)]
  exact h.trans (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
    (fun e _ => orderedFKPrescribedMarkUpper_nonneg (hU e) _)
    (fun e _ => orderedFKMeshMarkUpper_rate M J hJ g hg e)) (fkFreePartition_pos s d U hU).le)

private theorem one_le (x : W) (i : Fin (M+1)) :
    fkFreeAverage s d (graphFKCoupling M J g) (fun ω => @ite ℝ (ω (.inr (x,i)) = false) (Classical.propDecidable _) 1 0) ≤
      4*g/((M:ℝ)+1) := by
  have hp := marks_le s d J g hJ hg {.inr (x,i)}
  rw [Finset.prod_singleton] at hp
  convert! hp using 2
  funext ω
  cases h : ω (.inr (x,i)) <;> simp [orderedFKPrescribedMarks, orderedFKMeshMarkBit, h]

private theorem two_le (x : W) (i k : Fin (M+1)) :
    fkFreeAverage s d (graphFKCoupling M J g)
      (fun ω => @ite ℝ (i ≠ k ∧ ω (.inr (x,i)) = false ∧ ω (.inr (x,k)) = false) (Classical.propDecidable _) 1 0) ≤
      (4*g/((M:ℝ)+1))^2 := by
  by_cases h : i = k
  · simp [h, fkFreeAverage, sq_nonneg]
  · have hp := marks_le s d J g hJ hg {.inr (x,i), .inr (x,k)}
    rw [Finset.prod_insert (by simp [h]), Finset.prod_singleton] at hp
    simpa [h, orderedFKPrescribedMarks, orderedFKMeshMarkBit, orderedFKMeshMarkRate,
      pow_two] using hp

theorem bad_le [Fintype V] (f : V → W) (hM : M+1 = 2^n*w)
    {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) :
    fkFreeAverage s d (graphFKCoupling M J g)
        (fun ω => if bad f n a b ω then 1 else 0) ≤
      Fintype.card V * ((12*g + (4*g)^2) / (2:ℝ)^n) := by
  let U := graphFKCoupling (V:=W) M J g
  have hU := graphFKCoupling_nonneg (V:=W) M J g hg hJ
  let p := 4*g / ((M:ℝ)+1)
  have hp : 0 ≤ p := by unfold p; positivity
  have hmul : (w:ℝ) * p = 4*g / (2:ℝ)^n := by
    have hw := width_pos hM
    unfold p
    rw [← Nat.cast_add_one, hM, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have he : (12*g + (4*g)^2) / (2:ℝ)^n =
      3*((w:ℝ)*p) + (2:ℝ)^n*((w:ℝ)*((w:ℝ)*p^2)) := by
    rw [show (w:ℝ)*((w:ℝ)*p^2) = ((w:ℝ)*p)^2 by ring, hmul]
    field_simp
    ring
  rw [he, ← Finset.card_univ]
  apply some_le s d U hU (Finset.univ : Finset V)
  intro x _
  apply either_le s d U hU
  · let S : Finset ℕ := {0, a, b}
    have hc : (S.card : ℝ) ≤ 3 := by
      have h : S.card ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))
      exact_mod_cast h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) hp))
    apply some_le s d U hU S
    intro j hj
    have hj' : j < 2^n := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> first | assumption | positivity
    rw [← band_card hM hj']
    exact some_le s d U hU (band M n j) _ (fun i _ => one_le s d J g hJ hg (f x) i)
  · have hc : ((Finset.range (2^n)).card : ℝ) = (2:ℝ)^n := by simp
    rw [← hc]
    apply some_le s d U hU (Finset.range (2^n))
    intro j hj
    rw [← band_card hM (Finset.mem_range.mp hj)]
    apply some_le s d U hU (band M n j)
    intro i _
    exact some_le s d U hU (band M n j) _ (fun k _ => two_le s d J g hJ hg (f x) i k)

end Graph

section Good
variable [Fintype V] {f : V → W} {a b : ℕ} {ω : GraphFKEdge W E M → Bool}
    (q : V → Fin (M+1) → Bool)
    (hc : ∀ x i, ω (.inr (f x, i)) = true → q x i = q x (i+1))
    (hM : M+1 = 2^n*w) (h : ¬ bad f n a b ω)
include hc hM h
omit [Fintype W] [Fintype E]
open scoped Fin.NatCast

theorem constant_at (x : V) {j : ℕ} (hj : j < 2^n) (hjb : j ∈ ({0, a, b} : Finset ℕ))
    (i : Fin (M+1)) (hi : i ∈ band M n j) :
    q x ((j*w : ℕ) : Fin (M+1)) = q x i := by
  refine band_start (q x) hM hj (fun k hk => hc x k ?_) i hi
  by_contra! hn
  exact h ⟨x, Finset.mem_univ _, Or.inl ⟨j, hjb, k, hk, by simpa using hn⟩⟩

theorem agrees_iff (x : V) {j : ℕ} (hj : j < 2^n) :
    (∀ i ∈ band M n j, q x i = q x (i+1)) ↔
      q x ((j*w : ℕ) : Fin (M+1)) = q x (((j+1)*w : ℕ) : Fin (M+1)) := by
  refine band_agrees_iff (q x) (fun i => ω (.inr (f x, i)) = false) hM hj ?_ ?_
  · exact fun i hn => Bool.eq_false_iff.mpr fun hi => hn (hc x i hi)
  · exact fun ht => h ⟨x, Finset.mem_univ _, Or.inr ⟨j, Finset.mem_range.mpr hj, ht⟩⟩

end Good

end TFIMCKG.Unique
