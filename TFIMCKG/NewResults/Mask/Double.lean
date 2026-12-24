module

public import TFIMCKG.NewResults.Mask.Weights
public import TFIMCKG.NewResults.Blocks.Condition
import TFIMCKG.ExteriorWeylBasis

/-!
# Agreement and disagreement on two sheets

K.1 and K.2, pp. 146–147. On crossed edges the sheet swap changes
the sign of the coupling on the disagreement set alone. A common
field is visible only on the agreement set, and an opposite field
only on its complement. Dummy spins account for one power of two
per vertex in the product of the two mask partition functions.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {V E : Type} (s d : E → V)

/-- Sign of a sheet permutation, with true indicating a swap. -/
def sheetSign (p : E → Bool) (e : E) : ℝ := if p e then -1 else 1

theorem abs_sheetSign (p : E → Bool) (e : E) : |sheetSign p e| = 1 := by
  unfold sheetSign
  split <;> simp

variable [Fintype V] [Fintype E] [DecidableEq V]

def sheetPairWeight (J : E → ℝ) (p : E → Bool) (a b : V → ℝ) (x y : SpinConfig V) :=
  Real.exp ((∑ e, J e * (spin (x (s e)) * spin (if p e then y (d e) else x (d e)) +
      spin (y (s e)) * spin (if p e then x (d e) else y (d e)))) +
    ∑ i, ((a i + b i) * spin (x i) + (a i - b i) * spin (y i)))

def sheetPartition (J : E → ℝ) (p : E → Bool) (a b : V → ℝ) :=
  ∑ x, ∑ y, sheetPairWeight s d J p a b x y

omit [DecidableEq V] in
theorem sheetPairWeight_pos (J : E → ℝ) (p : E → Bool) (a b : V → ℝ) (x y : SpinConfig V) :
    0 < sheetPairWeight s d J p a b x y := Real.exp_pos _

theorem sheetPartition_pos (J : E → ℝ) (p : E → Bool) (a b : V → ℝ) :
    0 < sheetPartition s d J p a b :=
  Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ => Real.exp_pos _)
    Finset.univ_nonempty) Finset.univ_nonempty

theorem sheetPartition_trivial (J : E → ℝ) (a b : V → ℝ) :
    sheetPartition s d J (fun _ => false) a b =
      Real.exp (fieldLogZ s d J (a + b) + fieldLogZ s d J (a - b)) := by
  rw [sheetPartition,Real.exp_add,fieldLogZ,fieldLogZ,Real.exp_log
    (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _)),
    Real.exp_log (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _)),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [sheetPairWeight,disorderedIsingWeight,fkSpinWeight,← Real.exp_sum,
    ← Real.exp_add,Bool.false_eq_true,↓reduceIte,Pi.add_apply,Pi.sub_apply,mul_add,← mul_assoc,Finset.sum_add_distrib]
  congr 1
  ring

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem sheet_edge (J : E → ℝ) (p : E → Bool) (e : E)
    (c x y : SpinConfig V) :
    let z (v : V) := if c v then x v else y v
    let t := exteriorSpinXor c z
    J e * (spin (z (s e)) * spin (if p e then t (d e) else z (d e)) +
      spin (t (s e)) * spin (if p e then z (d e) else t (d e))) =
    maskBonds s d (sheetSign p * (2 • J)) c e * spin (x (s e)) * spin (x (d e)) +
    maskBonds s d (2 • J) (fun v => !(c v)) e * spin (y (s e)) * spin (y (d e)) := by
  intro z t
  cases hi : c (s e) <;> cases hj : c (d e) <;> cases he : p e <;>
    simp [z,t,exteriorSpinXor,maskBonds,sheetSign,hi,hj,he,spin_not,two_smul] <;> ring

omit [Fintype V] [DecidableEq V] in
private theorem sheet_field (a b : V → ℝ) (i : V) (c x y : SpinConfig V) :
    let z (v : V) := if c v then x v else y v
    (a i + b i) * spin (z i) + (a i - b i) * spin (exteriorSpinXor c z i) =
      maskField (2 • b) c i * spin (x i) +
      maskField (2 • a) (fun v => !(c v)) i * spin (y i) := by
  intro z
  cases h : c i <;> simp [z,exteriorSpinXor,maskField,h,spin_not,two_smul] <;> ring

omit [DecidableEq V] in
private theorem sheet_mask_weight (J : E → ℝ) (p : E → Bool) (a b : V → ℝ) (c x y : SpinConfig V) :
    let z (v : V) := if c v then x v else y v
    sheetPairWeight s d J p a b z (exteriorSpinXor c z) =
      disorderedIsingWeight s d (maskBonds s d (sheetSign p * (2 • J)) c) (maskField (2 • b) c) x *
      disorderedIsingWeight s d (maskBonds s d (2 • J) (fun v => !(c v)))
        (maskField (2 • a) (fun v => !(c v))) y := by
  intro z
  simp only [sheetPairWeight,disorderedIsingWeight,fkSpinWeight,← Real.exp_sum,
    ← Real.exp_add,z,sheet_edge s d J p _ c x y,sheet_field a b _ c x y,Finset.sum_add_distrib]
  congr 1
  ring

private theorem sheet_mask_sum (J : E → ℝ) (p : E → Bool) (a b : V → ℝ) (c : SpinConfig V) :
    Real.exp (maskLogZ s d (sheetSign p * (2 • J)) (2 • b) c +
      maskLogZ s d (2 • J) (2 • a) (fun v => !(c v))) =
      (Fintype.card (SpinConfig V) : ℝ) *
        ∑ z, sheetPairWeight s d J p a b z (exteriorSpinXor c z) := by
  let U := Finset.univ.filter (fun v => c v)
  let F (z : SpinConfig V) := sheetPairWeight s d J p a b z (exteriorSpinXor c z)
  rw [Real.exp_add,maskLogZ,maskLogZ,fieldLogZ,fieldLogZ,
    Real.exp_log (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _)),
    Real.exp_log (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _)),
    ← sum_block_resample U F,Finset.sum_mul,Finset.sum_comm (f := fun x y => F (U.piecewise y x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : U.piecewise x y = fun v => if c v then x v else y v := by
    funext v
    simp [U,Finset.piecewise]
  rw [he]
  exact (sheet_mask_weight s d J p a b c x y).symm

theorem maskSum_eq_card_mul_sheetPartition (J : E → ℝ) (p : E → Bool) (a b : V → ℝ) :
    maskSum s d (sheetSign p * (2 • J)) (2 • J) (2 • b) (2 • a) =
      (Fintype.card (SpinConfig V) : ℝ) * sheetPartition s d J p a b := by
  simp only [maskSum,sheet_mask_sum,← Finset.mul_sum]
  rw [Finset.sum_comm,sheetPartition]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have ht : Function.Involutive (fun c : SpinConfig V => exteriorSpinXor c x) :=
    fun c => ((exterior_spin_xor_relation _ c x).mpr rfl).symm
  exact Equiv.sum_comp (ht.toPerm _) (sheetPairWeight s d J p a b x)

theorem maskSum_eq_card_mul_exp (J : E → ℝ) (a b : V → ℝ) :
    maskSum s d (2 • J) (2 • J) (2 • b) (2 • a) =
      (Fintype.card (SpinConfig V) : ℝ) *
        Real.exp (fieldLogZ s d J (a + b) + fieldLogZ s d J (a - b)) := by
  have he := maskSum_eq_card_mul_sheetPartition s d J (fun _ => false) a b
  rw [sheetPartition_trivial] at he
  simpa [show sheetSign (fun _ : E => false) = 1 by funext; simp [sheetSign]] using he

end TFIMCKG
