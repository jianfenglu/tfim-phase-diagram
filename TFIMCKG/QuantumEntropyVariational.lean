module
public import TFIMCKG.QuantumEntropyResolvent

/-! Variational formula for the two-sided resolvent using *arbitrary* complex
matrix tests.  The optimizer is an explicit matrix in a pair of independently
chosen eigenbases; it need not be self-adjoint. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators ComplexOrder

def entropyScalarTest (d c : ℝ) (w z : ℂ) : ℝ :=
  2*(star z*((d:ℂ)*w)).re-c*‖z‖^2

private theorem entropyScalarTest_le (d c : ℝ) (hc : 0<c) (w z : ℂ) :
    entropyScalarTest d c w z ≤ (d^2/c)*‖w‖^2 := by
  unfold entropyScalarTest
  simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero, Complex.sq_norm,
    Complex.normSq_apply]
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  nlinarith [sq_nonneg (c*z.re-d*w.re),sq_nonneg (c*z.im-d*w.im)]

private theorem entropyScalarTest_opt (d c : ℝ) (hc : 0<c) (w : ℂ) :
    entropyScalarTest d c w (((d/c:ℝ):ℂ)*w) = (d^2/c)*‖w‖^2 := by
  unfold entropyScalarTest
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  field_simp [hc.ne']
  ring

variable {n : Type*} [Fintype n] [DecidableEq n]
def entropyMatrixTest (ρ σ : Matrix n n ℂ) (u : ℝ) (T : Matrix n n ℂ) : ℝ :=
  2*(Tᴴ*(ρ-σ)).trace.re - (Tᴴ*(u • (ρ*T)+(1-u) • (T*σ))).trace.re

omit [DecidableEq n] in
private theorem entropy_trace_cross (A B : Matrix n n ℂ) :
    (Aᴴ*B).trace.re = ∑ i, ∑ j, (star (A i j)*B i j).re := by
  simp only [Matrix.trace, Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  rw [Finset.sum_comm]

private theorem entropy_mixed_trace (U V : Matrix n n ℂ) (hU : U*Uᴴ=1) (hV : V*Vᴴ=1)
    (A B : Matrix n n ℂ) :
    (Aᴴ*B).trace = ((Uᴴ*A*V)ᴴ*(Uᴴ*B*V)).trace := by
  symm
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have he : Vᴴ*(Aᴴ*U)*(Uᴴ*B*V) = Vᴴ*(Aᴴ*(U*Uᴴ)*B)*V := by simp only [mul_assoc]
  rw [he,hU,mul_one, Matrix.trace_mul_comm _ V, ←mul_assoc, hV,one_mul]

private theorem entropyMatrixTest_eigenbasis (ρ σ : FaithfulDensityMatrix n)
    (u : ℝ) (T : Matrix n n ℂ) :
    let p := ρ.posDef.isHermitian
    let q := σ.posDef.isHermitian
    let U : Matrix n n ℂ := p.eigenvectorUnitary
    let V : Matrix n n ℂ := q.eigenvectorUnitary
    ∀ W Y : Matrix n n ℂ, W = Uᴴ*V → Y = Uᴴ*T*V →
    entropyMatrixTest ρ.matrix σ.matrix u T = ∑ i, ∑ j,
      entropyScalarTest (p.eigenvalues i-q.eigenvalues j)
        (entropyResolventDenom (p.eigenvalues i) (q.eigenvalues j) u) (W i j) (Y i j) := by
  intro p q U V W Y hW hY
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (p.eigenvalues i:ℂ))
  let E : Matrix n n ℂ := Matrix.diagonal (fun i => (q.eigenvalues i:ℂ))
  have hUl : Uᴴ*U = 1 := Unitary.coe_star_mul_self p.eigenvectorUnitary
  have hUr : U*Uᴴ = 1 := Unitary.coe_mul_star_self p.eigenvectorUnitary
  have hVl : Vᴴ*V = 1 := Unitary.coe_star_mul_self q.eigenvectorUnitary
  have hVr : V*Vᴴ = 1 := Unitary.coe_mul_star_self q.eigenvectorUnitary
  have hp : ρ.matrix = U*D*Uᴴ := p.spectral_theorem
  have hq : σ.matrix = V*E*Vᴴ := q.spectral_theorem
  have hleft : Uᴴ*ρ.matrix = D*Uᴴ := by rw [hp,←mul_assoc,←mul_assoc,hUl,one_mul]
  have hright : σ.matrix*V = V*E := by rw [hq,mul_assoc (V*E),hVl,mul_one]
  have hdiff : Uᴴ*(ρ.matrix-σ.matrix)*V=D*W-W*E := by
    rw [mul_sub,sub_mul,hleft,hW]
    simp only [mul_assoc,hright]
  have hmix : Uᴴ*(u • (ρ.matrix*T)+(1-u) • (T*σ.matrix))*V = u • (D*Y)+(1-u) • (Y*E) := by
    rw [mul_add,add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,hY]
    have hL : Uᴴ*(ρ.matrix*T)*V = D*(Uᴴ*T*V) := by
      rw [←mul_assoc Uᴴ,hleft]; simp only [mul_assoc]
    have hR : Uᴴ*(T*σ.matrix)*V = (Uᴴ*T*V)*E := by simp only [mul_assoc,hright]
    rw [hL,hR]
  unfold entropyMatrixTest
  rw [entropy_mixed_trace U V hUr hVr T (ρ.matrix-σ.matrix),hdiff,
    entropy_mixed_trace U V hUr hVr T (u • (ρ.matrix*T)+(1-u) • (T*σ.matrix)),hmix,
    ← hY,entropy_trace_cross,entropy_trace_cross,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [D,E,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Complex.real_smul,entropyScalarTest,entropyResolventDenom]
  have h₁ : (p.eigenvalues i:ℂ)*W i j-W i j*(q.eigenvalues j:ℂ) =
        ((p.eigenvalues i-q.eigenvalues j:ℝ):ℂ)*W i j := by push_cast; ring
  have h₂ : (u:ℂ)*((p.eigenvalues i:ℂ)*Y i j)+((1-u:ℝ):ℂ)*(Y i j*(q.eigenvalues j:ℂ)) =
        (((1-u)*q.eigenvalues j+u*p.eigenvalues i:ℝ):ℂ)*Y i j := by push_cast; ring
  have h₃ (a : ℝ) (y : ℂ) : (star y*((a:ℂ)*y)).re = a * ‖y‖^2 := by
    rw [mul_left_comm,Complex.re_ofReal_mul,Complex.star_def,Complex.conj_mul',
      ← Complex.ofReal_pow,Complex.ofReal_re]
  rw [h₁,h₂,h₃]

theorem quantumEntropyResolvent_isGreatest (ρ σ : FaithfulDensityMatrix n) {u : ℝ} (hu : u∈Set.Icc 0 1) :
    IsGreatest (Set.range (entropyMatrixTest ρ.matrix σ.matrix u)) (quantumEntropyResolvent ρ σ u) := by
  let p := ρ.posDef.isHermitian
  let q := σ.posDef.isHermitian
  let U : Matrix n n ℂ := p.eigenvectorUnitary
  let V : Matrix n n ℂ := q.eigenvectorUnitary
  let W := Uᴴ*V
  let d (i j : n) := p.eigenvalues i-q.eigenvalues j
  let c (i j : n) := entropyResolventDenom (p.eigenvalues i) (q.eigenvalues j) u
  have hc (i j : n) : 0 < c i j := entropyResolventDenom_pos (ρ.posDef.eigenvalues_pos i)
    (σ.posDef.eigenvalues_pos j) hu
  let Z : Matrix n n ℂ := Matrix.of (fun i j => ((d i j/c i j:ℝ):ℂ)*W i j)
  let T := U*Z*Vᴴ
  have hU : Uᴴ*U=1 := Unitary.coe_star_mul_self p.eigenvectorUnitary
  have hV : Vᴴ*V=1 := Unitary.coe_star_mul_self q.eigenvectorUnitary
  have hZ : Z=Uᴴ*T*V := by
    dsimp only [T]
    have h : Uᴴ*(U*Z*Vᴴ)*V = (Uᴴ*U)*Z*(Vᴴ*V) := by simp only [mul_assoc]
    rw [h,hU,hV,one_mul,mul_one]
  constructor
  · refine ⟨T,?_⟩
    rw [entropyMatrixTest_eigenbasis ρ σ u T W Z rfl hZ]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact entropyScalarTest_opt (d i j) (c i j) (hc i j) (W i j)
  · rintro v ⟨X,rfl⟩
    rw [entropyMatrixTest_eigenbasis ρ σ u X W (Uᴴ*X*V) rfl rfl]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      entropyScalarTest_le (d i j) (c i j) (hc i j) (W i j) ((Uᴴ*X*V) i j)

end TFIMCKG

