module
public import TFIMCKG.DisorderedTraceSimplex
public import TFIMCKG.PhysicalSemigroupTraceDual
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Matrix ingredients for the analytic trace-product bound: along the
tube the imaginary evolutions are unitary, and at a vertex the sole
positive exponential has unit trace. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped Topology Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators Classical

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private theorem disorderedExpo_imaginary_norm (A : Matrix n n ℂ) (hA : A.IsHermitian) (v : ℝ) :
    ‖exp (((v:ℂ)*Complex.I) • A)‖=1 := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  apply CStarRing.norm_of_mem_unitary
  apply exp_mem_unitary_of_mem_skewAdjoint
  change star (((v:ℂ)*Complex.I) • A) = -(((v:ℂ)*Complex.I) • A)
  change (((v:ℂ)*Complex.I) • A)ᴴ = -(((v:ℂ)*Complex.I) • A)
  simp [Matrix.conjTranspose_smul,hA.eq]

theorem disorderedExpo_complex_coeff_split (A : Matrix n n ℂ) (x y : ℝ) :
    exp (((x:ℂ)+(y:ℂ)*Complex.I) • A) =
      exp ((x:ℂ) • A) * exp (((y:ℂ)*Complex.I) • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _)

private theorem disordered_list_norm_prod_le (f : Fin m→Matrix n n ℂ) (R : ℝ) (hR : 0≤R)
    (l : List (Fin m)) (h : ∀ j∈l, ‖f j‖≤R) : ‖(l.map f).prod‖≤R^l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (h j (by simp))
      (ih (fun k hk=>h k (by simp [hk]))) (norm_nonneg _) hR)

def disorderedTraceMatrixProduct {m : ℕ} (A : Fin m→Matrix n n ℂ) (z : Fin m→ℂ) : ℂ :=
  ((List.finRange m).map (fun j=>exp (z j • A j))).prod.trace

theorem disorderedTraceMatrix_entire {m : ℕ} (A : Fin m→Matrix n n ℂ) (x y θ : Fin m→ℝ) :
    Differentiable ℂ (fun z : ℂ => disorderedTraceMatrixProduct A
      (fun j=>(x j:ℂ)+z*(y j:ℂ)+(θ j:ℂ)*Complex.I)) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  let F (j : Fin m) (z : ℂ) := exp (((x j:ℂ)+z*(y j:ℂ)+(θ j:ℂ)*Complex.I) • A j)
  have hF (j : Fin m) : Differentiable ℂ (F j) := by
    have he : Differentiable ℂ (exp : Matrix n n ℂ→Matrix n n ℂ) :=
      fun z => (NormedSpace.exp_analytic (𝕂:=ℂ) z).differentiableAt
    apply he.comp
    have hd : Differentiable ℂ (fun z : ℂ=>(x j:ℂ)+z*(y j:ℂ)+(θ j:ℂ)*Complex.I) := by fun_prop
    exact hd.smul_const _
  have hp (l : List (Fin m)) : Differentiable ℂ (fun z : ℂ=>(l.map (fun j=>F j z)).prod) := by
    induction l with
    | nil =>
      change Differentiable ℂ (fun _ : ℂ => (1:Matrix n n ℂ))
      exact differentiable_const _
    | cons j l ih =>
      change Differentiable ℂ (fun z : ℂ=>F j z * (l.map (fun k=>F k z)).prod)
      exact (hF j).mul ih
  exact (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.differentiable.comp (hp _)

theorem disorderedTraceMatrix_tube_bounded {m : ℕ} (A : Fin m→Matrix n n ℂ)
    (hA : ∀ j,(A j).IsHermitian) :
    ∃ M : ℝ, ∀ x y : Fin m→ℝ, x∈stdSimplex ℝ (Fin m) →
      ‖disorderedTraceMatrixProduct A (disorderedSimplexTubePoint x y)‖≤M := by
  let tr := (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  let E := (fun p : Fin m × ℝ => exp ((p.2:ℂ) • A p.1))
  have hE : Continuous E := by
    apply exp_continuous.comp
    exact (Complex.continuous_ofReal.comp continuous_snd).smul (continuous_of_discreteTopology.comp continuous_fst)
  have hK : IsCompact ((Set.univ : Set (Fin m)) ×ˢ Set.Icc (0:ℝ) 1) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨C,hC⟩ := (hK.image (continuous_norm.comp hE)).bddAbove
  let C' := max C 0
  have hC' : 0≤C' := le_max_right _ _
  refine ⟨‖tr‖*C'^m,?_⟩
  intro x y hx
  let f (j : Fin m) := exp (disorderedSimplexTubePoint x y j • A j)
  have hf (j : Fin m) : ‖f j‖≤C' := by
    have hj : x j∈Set.Icc (0:ℝ) 1 := ⟨hx.1 j, Finset.single_le_sum
      (f:=x) (fun i _=>hx.1 i) (Finset.mem_univ j) |>.trans_eq hx.2⟩
    have hg : ‖exp ((x j:ℂ) • A j)‖≤C := hC ⟨(j,x j),⟨Set.mem_univ _,hj⟩,rfl⟩
    unfold f disorderedSimplexTubePoint
    rw [disorderedExpo_complex_coeff_split]
    exact ((norm_mul_le _ _).trans (by rw [disorderedExpo_imaginary_norm _ (hA j),mul_one]; exact hg)).trans
      (le_max_left _ _)
  change ‖tr ((List.finRange m).map f).prod‖≤_
  exact (tr.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (by simpa using disordered_list_norm_prod_le f C' hC' (List.finRange m) (fun j _=>hf j)) (norm_nonneg _))

theorem disorderedTraceMatrix_vertex {m : ℕ} (A : Fin m→Matrix n n ℂ)
    (hA : ∀ j,(A j).IsHermitian) (hZ : ∀ j,(exp (A j)).trace=1)
    (k : Fin m) (y : Fin m→ℝ) :
    ‖disorderedTraceMatrixProduct A (disorderedSimplexTubePoint (Pi.single k 1) y)‖≤1 := by
  let L := List.finRange m
  let f (j : Fin m) := exp (disorderedSimplexTubePoint (Pi.single k 1) y j • A j)
  let U := exp (((y k:ℂ)*Complex.I) • A k)
  have hU : ‖U‖=1 := disorderedExpo_imaginary_norm _ (hA k) _
  have hk : k∈L := by simp [L]
  obtain ⟨P,S,hS⟩ := List.append_of_mem hk
  have hN : L.Nodup := List.nodup_finRange m
  rw [hS] at hN
  have hkp : k∉P := fun h=> (List.nodup_append.mp hN).2.2 k h k List.mem_cons_self rfl
  have hks : k∉S := (List.nodup_cons.mp ((List.nodup_append.mp hN).2.1)).1
  have hf (j : Fin m) (hj : j≠k) : ‖f j‖=1 := by
    unfold f disorderedSimplexTubePoint
    rw [Pi.single_eq_of_ne hj,Complex.ofReal_zero,zero_add]
    exact disorderedExpo_imaginary_norm _ (hA j) _
  have hfp : ‖(P.map f).prod‖≤1 := by
    simpa only [one_pow] using disordered_list_norm_prod_le f 1 zero_le_one P
      (fun j h=> (hf j (fun he=>hkp (he ▸ h))).le)
  have hfs : ‖(S.map f).prod‖≤1 := by
    simpa only [one_pow] using disordered_list_norm_prod_le f 1 zero_le_one S
      (fun j h=> (hf j (fun he=>hks (he ▸ h))).le)
  have hFk : f k=exp (A k)*U := by
    unfold f disorderedSimplexTubePoint U
    rw [Pi.single_eq_same,disorderedExpo_complex_coeff_split,Complex.ofReal_one,one_smul]
  let X := (P.map f).prod
  let Y := (S.map f).prod
  let G := exp (A k)
  have hG : G.PosSemidef := by
    have h := gibbsWeight_posDef (-(A k)) (hA k).neg
    simpa only [gibbsWeight,neg_neg] using h.posSemidef
  have hT : matrixTraceNorm G=1 := matrixTraceNorm_posSemidef_one hG (hZ k)
  have hZ' : ‖U*Y*X‖≤1 := by
    exact (norm_mul_le _ _).trans ((mul_le_mul
      ((norm_mul_le _ _).trans_eq (by rw [hU,one_mul]) |>.trans hfs) hfp (norm_nonneg _) zero_le_one).trans_eq (by norm_num))
  change ‖((L.map f).prod).trace‖≤1
  rw [hS,List.map_append,List.prod_append,List.map_cons,List.prod_cons,hFk]
  change ‖(X*((G*U)*Y)).trace‖≤1
  have hcyc : (X*((G*U)*Y)).trace=(U*Y*X*G).trace := by
    calc
      _ = (G*(U*Y*X)).trace := by rw [Matrix.trace_mul_comm X]; simp only [mul_assoc]
      _ = _ := Matrix.trace_mul_comm _ _
  rw [hcyc]
  exact (norm_trace_mul_le_opNorm_mul_traceNorm (U*Y*X) G).trans (by rw [hT,mul_one];exact hZ')

theorem disorderedTraceMatrix_normalized {m : ℕ} (A : Fin m→Matrix n n ℂ)
    (hA : ∀ j,(A j).IsHermitian) (hZ : ∀ j,(exp (A j)).trace=1)
    (x : Fin m→ℝ) (hx : x∈stdSimplex ℝ (Fin m)) :
    ‖disorderedTraceMatrixProduct A (fun i=>(x i:ℂ))‖≤1 := by
  obtain ⟨M,hM⟩ := disorderedTraceMatrix_tube_bounded A hA
  have hh := disorderedSimplexTube_three_lines (disorderedTraceMatrixProduct A)
    (disorderedTraceMatrix_entire A) M hM (disorderedTraceMatrix_vertex A hA hZ) x 0 hx
  have h0 : disorderedSimplexTubePoint x 0 = fun i=>(x i:ℂ) := by
    funext i
    simp only [disorderedSimplexTubePoint,Pi.zero_apply,Complex.ofReal_zero,zero_mul,add_zero]
  rw [h0] at hh
  exact hh

end TFIMCKG
