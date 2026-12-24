module

public import TFIMCKG.NewResults.Slab.Bare
import TFIMCKG.OrderedFKMarkedMeshUpper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-column comparison with jump weights

Fix the exterior once. The common normalizing factor depends on the
exterior, but not on the two new traces. Upper and lower distortion
constants depend only on the spatial rate.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L M : ℕ} {b : Boundary} {i j : Site L} {K g : ℝ} {u : Fin (M+1) → ℝ}

def slabJumpRate (M : ℕ) (g : ℝ) := Real.tanh (2 * (g / (↑(M+1 : ℕ) : ℝ)))

theorem slabJumpRate_pos (M : ℕ) (hg : 0 < g) : 0 < slabJumpRate M g := by
  rw [slabJumpRate,Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)

theorem slabJumpRate_upper (M : ℕ) (hg : 0 < g) :
    ((M:ℝ) + 1) * slabJumpRate M g ≤ 4 * g := by
  rw [slabJumpRate, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  refine (mul_le_mul_of_nonneg_left (orderedFK_tanh_le_twice (by positivity))
    (Nat.cast_nonneg _)).trans_eq ?_
  field_simp
  ring

theorem slabJumpRate_lower (M : ℕ) (hg : 0 < g) :
    (2*g) / Real.cosh (2*g) ≤ (↑(M+1 : ℕ) : ℝ) * slabJumpRate M g := by
  let n := (↑(M+1 : ℕ) : ℝ)
  have hn : 1 ≤ n := by unfold n; exact_mod_cast Nat.succ_pos M
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have ht : 0 ≤ 2*(g/n) := by positivity
  have h₁ := Real.self_le_sinh_iff.mpr ht
  have h₂ : Real.cosh (2*(g/n)) ≤ Real.cosh (2*g) := by
    rw [Real.cosh_le_cosh,abs_of_nonneg ht,abs_of_pos (by positivity : 0 < 2*g)]
    exact mul_le_mul_of_nonneg_left (div_le_self hg.le hn) (by norm_num)
  rw [slabJumpRate, Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc]
  refine div_le_div₀ (mul_nonneg hn₀.le (ht.trans h₁)) ?_ (Real.cosh_pos _) h₂
  exact le_trans (by field_simp; exact le_rfl : 2*g ≤ n*(2*(g/n))) (mul_le_mul_of_nonneg_left h₁ hn₀.le)

def slabTraceMass (q : ℝ) (p : SlabTraces M) : ℝ :=
  q ^ (slabJumps p.1).card * q ^ (slabJumps p.2).card

theorem slabTraceMass_pos {q : ℝ} (hq : 0 < q) (p : SlabTraces M) :
    0 < slabTraceMass q p :=
  mul_pos (pow_pos hq _) (pow_pos hq _)

/-- Common factor for the two periodic column partitions. -/
def slabColumnScale (M : ℕ) (g : ℝ) :=
  (2 * Real.cosh (2 * trotterTemporalIsing (g / (↑(M+1 : ℕ) : ℝ)))) ^ (M+1)

theorem slabColumnScale_pos (M : ℕ) (g : ℝ) : 0 < slabColumnScale M g :=
  pow_pos (mul_pos (by norm_num) (Real.cosh_pos _)) _

theorem slabColumnScale_bounds (hg : 0 < g) (p : SlabTrace M) :
    let Z := replicaMass id (fun t => t+1)
      (fun _ => trotterTemporalIsing (g / (↑(M+1 : ℕ) : ℝ))) p
    let w := slabColumnScale M g * (slabJumpRate M g) ^ (slabJumps p).card
    w ≤ Z ∧ Z ≤ 2 * w := by
  intro Z w
  have hp : 0 < w := mul_pos (slabColumnScale_pos M g) (pow_pos (slabJumpRate_pos M hg) _)
  have h : 1 ≤ Z / w ∧ Z / w ≤ 2 := replicaMass_cycle_trotter_div_bounds hg p
  exact ⟨(one_le_div hp).mp h.1, (div_le_iff₀ hp).mp h.2⟩

/-- The same scale works for all choices of the two color traces. -/
theorem slabPaint_mass (hij : i ≠ j) (b : Boundary) (hK : 0 ≤ K) (hg : 0 < g)
    (hu : ∀ t, u t ∈ Set.Icc (K/2) K) (c : SpinConfig (FKTrotterVertex L M)) :
    let J := slabCycleCoupling (L := L) (b := b) g u
    ∃ Z : ℝ, 0 < Z ∧ ∀ p : SlabTraces M,
      let w := Z * slabTraceMass (slabJumpRate M g) p
      let W := replicaMass fkTrotterSrc fkTrotterDst J (slabPaint i j c p)
      w ≤ Real.exp (16*K) * W ∧ W ≤ 4 * Real.exp (16*K) * w := by
  intro J
  let E := replicaMass fkTrotterSrc fkTrotterDst
    (simonInsideWeight fkTrotterSrc fkTrotterDst (slabExterior i j) J) c
  let B := slabColumnScale M g
  let q := slabJumpRate M g
  let N := (Fintype.card (SlabTraces M) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  have he : 0 < E := replicaMass_pos _ _ _ _
  have hb : 0 < B := slabColumnScale_pos _ _
  refine ⟨E * B^2 / N,by positivity,?_⟩
  intro p w W
  let W₀ := replicaMass fkTrotterSrc fkTrotterDst (slabBare i j J) (slabPaint i j c p)
  let f (x : SlabTrace M) := replicaMass id (fun t => t+1)
      (fun _ => trotterTemporalIsing (g / (↑(M+1 : ℕ) : ℝ))) x
  let a (x : SlabTrace M) := B * q ^ (slabJumps x).card
  have ha (x) : 0 < a x := mul_pos hb (pow_pos (slabJumpRate_pos M hg) _)
  have hf (x) : a x ≤ f x ∧ f x ≤ 2 * a x := slabColumnScale_bounds hg x
  have hz : N * W₀ = E * f p.1 * f p.2 := slabBare_mass hij b g u c p
  have hw : N * w = E * a p.1 * a p.2 := by
    change N * (E * B^2 / N * (q ^ _ * q ^ _)) = E * (B * q ^ _) * (B * q ^ _)
    field_simp
  have h₁ : w ≤ W₀ := by
    apply le_of_mul_le_mul_left _ hn
    rw [hz,hw]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf _).1 he.le) (hf _).1
      (ha _).le (mul_nonneg he.le ((ha _).le.trans (hf _).1))
  have h₂ : W₀ ≤ 4 * w := by
    apply le_of_mul_le_mul_left _ hn
    rw [hz, mul_left_comm N, hw]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hf p.1).2 he.le) (hf p.2).2
      ((ha _).le.trans (hf _).1) (by have := ha p.1; positivity)).trans_eq ?_
    ring
  obtain ⟨h₃,h₄⟩ := slabBare_mass_bounds i j b hK hg hu (slabPaint i j c p)
  refine ⟨h₁.trans h₄, h₃.trans ?_⟩
  rw [mul_assoc (4:ℝ),mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le

end TFIMCKG
