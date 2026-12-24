module
public import TFIMCKG.GaussianCutHS

/-! Two-ended product rule for the truncated proposal words in (4.5).
The words may be different on the left and on the right, as they are
after the actual imaginary-time shift. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem exterior_word_prod_norm (W : List (Matrix n n ℂ)) {c : ℝ} (hc : 1≤c)
    (hW : ∀ A∈W, ‖A‖≤c) : ‖W.prod‖≤c^W.length := by
  induction W with
  | nil => simp
  | cons A W ih =>
    have hA := hW A (by simp)
    have hW₀ := ih (fun B hB=>hW B (List.mem_cons_of_mem _ hB))
    simp only [List.prod_cons,List.length_cons,pow_succ]
    exact (norm_mul_le A W.prod).trans ((mul_le_mul hA hW₀ (norm_nonneg _) (by linarith)).trans_eq (mul_comm _ _))

theorem exterior_word_gradient_norm (W : List (Matrix n n ℂ × Matrix n n ℂ))
    (Y : Matrix n n ℂ) {c : ℝ} (hc : 1≤c)
    (hW : ∀ A∈W, ‖A.1‖≤c ∧ ‖A.2‖≤c) :
    cutHSNorm ((W.map Prod.fst).prod*Y-Y*(W.map Prod.snd).prod)≤
      c^W.length*(W.map fun A=>cutHSNorm (A.1*Y-Y*A.2)).sum := by
  induction W with
  | nil =>
    change cutHSNorm ((1:Matrix n n ℂ)*Y-Y*1)≤c^0*0
    rw [one_mul,mul_one, sub_self, mul_zero,show cutHSNorm (0:Matrix n n ℂ)=0 from by open scoped Matrix.Norms.Frobenius in exact norm_zero]
  | cons A W ih =>
    let L := (W.map Prod.fst).prod
    let R := (W.map Prod.snd).prod
    let b := (W.map fun A => cutHSNorm (A.1*Y-Y*A.2)).sum
    let m := cutHSNorm (A.1*Y-Y*A.2)
    have hA := hW A (by simp)
    have hWs (B : Matrix n n ℂ × Matrix n n ℂ) (hb : B∈W) := hW B (List.mem_cons_of_mem _ hb)
    have hrem : cutHSNorm (L*Y-Y*R)≤c^W.length*b := ih hWs
    have hR : ‖R‖≤c^W.length := by
      simpa [R] using exterior_word_prod_norm (W.map Prod.snd) hc (fun B hB=>by
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hB
        exact (hWs q hq).2)
    have h0 : 0≤c := by linarith
    have hid : A.1*L*Y-Y*(A.2*R)=A.1*(L*Y-Y*R)+(A.1*Y-Y*A.2)*R := by noncomm_ring
    have hL : cutHSNorm (A.1*(L*Y-Y*R))≤c*(c^W.length*b) :=
      (cutHSNorm_mul_left _ _).trans ((mul_le_mul_of_nonneg_right hA.1 (cutHSNorm_nonneg _)).trans (mul_le_mul_of_nonneg_left hrem h0))
    have hR₀ : cutHSNorm ((A.1*Y-Y*A.2)*R)≤c^W.length*m :=
      (cutHSNorm_mul_right _ _).trans (mul_le_mul_of_nonneg_right hR (cutHSNorm_nonneg _))
    change cutHSNorm (A.1*L*Y-Y*(A.2*R))≤c^(W.length+1)*(m+b)
    rw [hid]
    have hm : 0≤m := cutHSNorm_nonneg _
    have hp : 0≤c^W.length := pow_nonneg h0 _
    open scoped Matrix.Norms.Frobenius in
    have hsum : cutHSNorm (A.1*(L*Y-Y*R)+(A.1*Y-Y*A.2)*R) ≤
        cutHSNorm (A.1*(L*Y-Y*R))+cutHSNorm ((A.1*Y-Y*A.2)*R) := norm_add_le _ _
    apply (hsum.trans (add_le_add hL hR₀)).trans
    rw [pow_succ]
    have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg hp hm)
    nlinarith only [hh]

end TFIMCKG
