module
public import TFIMCKG.ExteriorClosedProjection
public import TFIMCKG.ExteriorMixtureEntropy

/-! The finite-matrix Powers–Størmer inequality. The trace norm is the
draft's literal dual nuclear norm, with no dimension factor. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private def spectralHom {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    (n→ℂ)→ₐ[ℂ] Matrix n n ℂ :=
  (Unitary.conjStarAlgAut ℂ _ hD.eigenvectorUnitary).toAlgEquiv.toAlgHom.comp
    (Matrix.diagonalAlgHom (n:=n) (α:=ℂ) ℂ)

private theorem spectralHom_apply {D : Matrix n n ℂ} (hD : D.IsHermitian) (v : n→ℂ) :
    spectralHom hD v = (hD.eigenvectorUnitary : Matrix n n ℂ)*
      Matrix.diagonal v*(hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  change Unitary.conjStarAlgAut ℂ _ hD.eigenvectorUnitary (Matrix.diagonal v)=_
  rw [Unitary.conjStarAlgAut_apply]
  rfl

private theorem spectralHom_psd {D : Matrix n n ℂ} (hD : D.IsHermitian) (v : n→ℝ)
    (hv : ∀ i,0≤v i) : (spectralHom hD (fun i=>(v i:ℂ))).PosSemidef := by
  have hd : (Matrix.diagonal (fun i=>(v i:ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hv i
  rw [spectralHom_apply]
  simpa only [Matrix.conjTranspose_conjTranspose,mul_assoc] using
    hd.conjTranspose_mul_mul_same (hD.eigenvectorUnitary : Matrix n n ℂ)ᴴ

/-- Square-root Hilbert–Schmidt distance is bounded by the trace
distance for arbitrary PSD matrices, including singular ones. -/
theorem exterior_powers_stormer {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    cutHSNorm (CFC.sqrt A - CFC.sqrt B)^2 ≤ matrixTraceNorm (A-B) := by
  let X := CFC.sqrt A
  let Y := CFC.sqrt B
  have hX : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hY : Y.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hXA : X*X=A := CFC.sqrt_mul_sqrt_self _ hA.nonneg
  have hYB : Y*Y=B := CFC.sqrt_mul_sqrt_self _ hB.nonneg
  let D := X-Y
  have hD : D.IsHermitian := hX.isHermitian.sub hY.isHermitian
  let F := spectralHom hD
  let a (i : n) : ℝ := hD.eigenvalues i
  let P := F (fun i=>((max (a i) 0:ℝ):ℂ))
  let N := F (fun i=>((max (-a i) 0:ℝ):ℂ))
  let S := F (fun i=>if 0≤a i then 1 else -1)
  have hDa : D = F (fun i=>(a i:ℂ)) := by
    unfold F a
    rw [spectralHom_apply]
    exact hD.spectral_theorem
  have hP : P.PosSemidef := spectralHom_psd hD _ (fun _=>le_max_right _ _)
  have hN : N.PosSemidef := spectralHom_psd hD _ (fun _=>le_max_right _ _)
  have hsub : D=P-N := by
    rw [hDa]
    unfold P N
    rw [←map_sub]
    congr 1
    funext i
    change (a i:ℂ)=(max (a i) 0:ℝ)-(max (-a i) 0:ℝ)
    by_cases ha : 0≤a i
    · rw [max_eq_left ha,max_eq_right (neg_nonpos.mpr ha)]
      simp
    · have hn : a i≤0 := (le_of_not_ge ha)
      rw [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn)]
      simp
  have hmul : S*D=P+N := by
    rw [hDa]
    unfold S P N
    rw [←map_mul,←map_add]
    congr 1
    funext i
    change (if 0≤a i then 1 else (-1:ℂ)) * (a i:ℂ) =
      (max (a i) 0:ℝ)+(max (-a i) 0:ℝ)
    by_cases ha : 0≤a i
    · rw [ite_eq_left ha,max_eq_left ha,max_eq_right (neg_nonpos.mpr ha)]
      simp
    · have hn : a i≤0 := (le_of_not_ge ha)
      rw [ite_eq_right ha,max_eq_right hn,max_eq_left (neg_nonneg.mpr hn)]
      simp
  have hcomm : D*S=S*D := by
    rw [hDa]
    unfold S
    rw [←map_mul,←map_mul,mul_comm]
  have hS : ‖S‖≤1 := by
    unfold S F spectralHom
    change ‖Unitary.conjStarAlgAut ℂ _ hD.eigenvectorUnitary (Matrix.diagonal
      (fun i=>if 0≤a i then 1 else (-1:ℂ)))‖≤1
    rw [StarAlgEquiv.norm_map,Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (x:=fun i : n=>if 0≤a i then (1:ℂ) else -1) (by norm_num : (0:ℝ)≤1)).2 ?_
    intro i
    split <;> simp
  have hp : 0≤(P*Y).trace.re := by
    have h := matrix_weighted_trace_mono hP hY.nonneg
    simpa using h
  have hn : 0≤(N*X).trace.re := by
    have h := matrix_weighted_trace_mono hN hX.nonneg
    simpa using h
  have he : (S*(A-B)).trace.re = (D*D).trace.re+2*(P*Y).trace.re+2*(N*X).trace.re := by
    have hxy : A-B=X*D+D*Y := by rw [←hXA,←hYB]; unfold D; noncomm_ring
    have ht : (S*(X*D)).trace=(D*S*X).trace := by
      rw [←mul_assoc,Matrix.trace_mul_comm (S*X) D,mul_assoc]
    rw [hxy,Matrix.mul_add,Matrix.trace_add,ht,←mul_assoc,hcomm,hmul,Complex.add_re]
    nth_rw 1 [hsub]
    change _ = ((P-N)*(X-Y)).trace.re+_+_
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_add,Matrix.trace_sub,Complex.add_re,Complex.sub_re]
    ring
  have htrace : (S*(A-B)).trace.re≤matrixTraceNorm (A-B) := by
    calc
      _ ≤ |(S*(A-B)).trace.re| := le_abs_self _
      _ ≤ ‖(S*(A-B)).trace‖ := Complex.abs_re_le_norm _
      _ ≤ ‖S‖*matrixTraceNorm (A-B) := norm_trace_mul_le_opNorm_mul_traceNorm _ _
      _ ≤ _ := mul_le_of_le_one_left (by unfold matrixTraceNorm; positivity) hS
  change cutHSNorm D^2≤_
  rw [cutHSNorm_sq,←Complex.ofReal_re (gaussianHSNormSq D),
    ←trace_conjTranspose_mul_eq_gaussianHSNormSq,hD.eq]
  linarith only [he,htrace,hp,hn]

end TFIMCKG
