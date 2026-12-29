module
public import TFIMCKG.Unconditional.Gross.Convolution

/-! The Pauli word product in the project's computational-basis sign
convention. Conjugation changes only a phase of norm one. -/

@[expose] public noncomputable section
namespace TFIMCKG.Gross
open scoped BigOperators Matrix
variable {s : Type*}

private theorem xor_entry (a c u v : SpinConfig s) :
    exteriorSpinXor c v = exteriorSpinXor a u ↔
    u = exteriorSpinXor (exteriorSpinXor a c) v := by
  have hx (i j k l : Bool) : (j ^^ l) = (i ^^ k) ↔ k = ((i ^^ j) ^^ l) := by
    revert i j k l
    decide
  rw [funext_iff, funext_iff]
  exact forall_congr' fun _ => hx _ _ _ _

private theorem walsh_bit (a b d v : Bool) :
    star (if b then (spin (a ^^ v) : ℂ) else 1) * (if d then (spin v : ℂ) else 1) =
    (if b then (spin (!a) : ℂ) else 1) * (if b ^^ d then (spin v : ℂ) else 1) := by
  cases a <;> cases b <;> cases d <;> cases v <;> norm_num [spin, Complex.star_def]

variable [Fintype s] [DecidableEq s]

omit [DecidableEq s] in
private theorem walsh_entry (a b d v : SpinConfig s) :
    star (exteriorWalsh b (exteriorSpinXor a v)) * exteriorWalsh d v =
    exteriorWalsh b (fun i => !(a i)) * exteriorWalsh (exteriorSpinXor b d) v := by
  unfold exteriorWalsh
  rw [star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => walsh_bit _ _ _ _

theorem weyl_adj_mul (a b c d : SpinConfig s) :
    (exteriorWeyl a b)ᴴ * exteriorWeyl c d =
      exteriorWalsh b (fun i => !(a i ^^ c i)) •
        exteriorWeyl (exteriorSpinXor a c) (exteriorSpinXor b d) := by
  ext u v
  rw [Matrix.mul_apply, Finset.sum_eq_single (exteriorSpinXor c v)]
  · simp only [Matrix.conjTranspose_apply, exteriorWeyl, ite_true, Matrix.smul_apply,
      smul_eq_mul, xor_entry]
    by_cases h : u = exteriorSpinXor (exteriorSpinXor a c) v
    · rw [ite_eq_left h, ite_eq_left h, h]
      exact walsh_entry _ _ _ _
    · simp [h]
  · intro w _ hw
    simp [exteriorWeyl, hw]
  · simp

end TFIMCKG.Gross
