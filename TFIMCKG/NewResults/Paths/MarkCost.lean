module

public import TFIMCKG.NewResults.Paths.Record

/-! Interaction-picture bound for a finite marked segment, L5901.
The initial configuration costs one factor of two per observed site.
No such factor occurs at subsequent steps. -/

@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace Set
open scoped Matrix Matrix.Norms.L2Operator

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem meshMark_cons (B : Finset ι) (Q T : SpinCutMatrix ι) {N : ℕ} (h : ℝ)
    (x a : SpinConfig B) (v : Fin N → SpinConfig B) :
    meshMark B (exp ((((N:ℝ)+1)*h) • Q)) T (x, Fin.cons a v) =
      exp ((((N:ℝ)+1)*h) • Q) * meshMask B a T * exp ((-((N:ℝ)*h)) • Q) *
        meshMark B (exp (((N:ℝ)*h) • Q)) T (x,v) := by
  have hi : exp ((-((N:ℝ)*h)) • Q) * exp (((N:ℝ)*h) • Q) = 1 := by
    rw [neg_smul, ← Matrix.exp_add_of_commute _ _ (Commute.refl (((N:ℝ)*h) • Q)).neg_left,
      neg_add_cancel, exp_zero]
  simp only [meshMark, meshKernel, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    List.prod_cons]
  rw [mul_assoc (exp _ * _) (exp _) (exp _ * _), ← mul_assoc (exp _) (exp _), hi, one_mul]
  simp only [mul_assoc]

omit [Fintype ι] in
theorem sum_meshRecord_cons (B : Finset ι) {N : ℕ} (f : MeshRecord B (N+1) → ℝ) :
    ∑ w, f w = ∑ a : SpinConfig B, ∑ v : MeshRecord B N, f (v.1, Fin.cons a v.2) := by
  conv_rhs => rw [Finset.sum_comm, Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  let e := Fin.consEquiv (n := N) (fun _ => SpinConfig B)
  rw [← Equiv.sum_comp e (fun v => f (x,v)), Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem meshMark_cost (B : Finset ι) (Q T : SpinCutMatrix ι)
    {s h d : ℝ} (hh : 0 ≤ h)
    (hstep : ∀ t ∈ Icc (0:ℝ) s, (∑ a, ‖exp (t • Q) * meshMask B a T *
      exp ((-(t-h)) • Q)‖) ≤ d)
    (N : ℕ) (hN : (N:ℝ)*h ≤ s) :
    (∑ w : MeshRecord B N, ‖meshMark B (exp (((N:ℝ)*h) • Q)) T w‖) ≤ 2^B.card * d^N := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_smul, exp_zero, meshMark, one_mul,
      meshKernel, List.ofFn_zero, List.prod_nil, pow_zero, mul_one]
    calc
      _ ≤ ∑ _ : MeshRecord B 0, (1:ℝ) := Finset.sum_le_sum fun w _ => meshInitial_norm B w.1
      _ = _ := by simp [MeshRecord, SpinConfig]
  | succ N ih =>
    rw [Nat.cast_succ] at hN ⊢
    let D := fun a => exp ((((N:ℝ)+1)*h) • Q) * meshMask B a T * exp ((-((N:ℝ)*h)) • Q)
    have hd : (∑ a, ‖D a‖) ≤ d := by
      have H := hstep (((N:ℝ)+1)*h) ⟨by positivity,hN⟩
      rwa [show ((N:ℝ)+1)*h-h = N*h by ring] at H
    rw [sum_meshRecord_cons]
    simp only [meshMark_cons]
    have hn := ih (by linarith)
    calc
      _ ≤ ∑ a, ∑ v : MeshRecord B N, ‖D a‖ *
          ‖meshMark B (exp (((N:ℝ)*h) • Q)) T v‖ :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => norm_mul_le _ _
      _ ≤ d * (2^B.card * d^N) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        exact mul_le_mul hd hn (by positivity) (le_trans (by positivity) hd)
      _ = _ := by ring

end TFIMCKG
