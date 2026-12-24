module
public import TFIMCKG.ExteriorScreenExpectation
public import TFIMCKG.ExteriorHeatClockTrace

/-! First-half 5.4 bridge for the exact Gibbs source screen. The full
two-sech Fourier average uses an integrable π-clock, obtained by interpolating
the 2π modular bound with the trivial unitary bound. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exterior_abs_trace_gram_le (A Y : Matrix n n ℂ) :
    |(A*(Y*Yᴴ)).trace.re|≤‖A‖*cutHSNorm Y^2 := by
  have htr : (A*(Y*Yᴴ)).trace = inner ℂ (gaussianVectorizeEquiv n Y) (gaussianVectorizeEquiv n (A*Y)) := by
    rw [gaussianVectorize_inner,gaussianHSPairing,Matrix.trace_mul_comm Yᴴ,←mul_assoc]
  rw [htr]
  apply (Complex.abs_re_le_norm _).trans
  have h := norm_inner_le_norm (𝕜:=ℂ) (gaussianVectorizeEquiv n Y) (gaussianVectorizeEquiv n (A*Y))
  rw [exterior_gaussianVec_norm_eq_HS,exterior_gaussianVec_norm_eq_HS] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (cutHSNorm_mul_left A Y) (cutHSNorm_nonneg Y)).trans_eq (by ring))

theorem exterior_abs_trace_gram_right_le (A Y : Matrix n n ℂ) :
    |(A*(Yᴴ*Y)).trace.re|≤‖A‖*cutHSNorm Y^2 := by
  simpa only [Matrix.conjTranspose_conjTranspose,cutHSNorm_conjTranspose] using
    exterior_abs_trace_gram_le A Yᴴ

theorem exterior_interpolate_exponential_history {x a z s : ℝ} (ha : 0≤a) (hz : 0≤z)
    (h₂ : x≤2) (hsmall : x≤z+a*Real.exp (2*Real.pi*|s|)) :
    x≤z+Real.sqrt (2*a)*Real.exp (Real.pi*|s|) := by
  let k := Real.exp (Real.pi*|s|)
  have hk : 0≤k := (Real.exp_pos _).le
  have he : Real.exp (2*Real.pi*|s|)=k^2 := by
    unfold k
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  rw [he] at hsmall
  have hmin : x ≤ z+min 2 (a*k^2) := by
    rw [add_min]
    exact le_min (h₂.trans (le_add_of_nonneg_left hz)) hsmall
  have he' : Real.sqrt (2*(a*k^2))=Real.sqrt (2*a)*k := by
    rw [←mul_assoc,Real.sqrt_mul (by positivity : 0≤2*a),Real.sqrt_sq hk]
  rw [←he']
  apply hmin.trans
  apply add_le_add (le_refl z)
  apply Real.le_sqrt_of_sq_le
  have hn : 0≤min 2 (a*k^2) := le_min (by norm_num) (by positivity)
  have h₁ := min_le_left 2 (a*k^2)
  have h₂' := min_le_right 2 (a*k^2)
  rw [pow_two]
  exact mul_le_mul h₁ h₂' hn (by norm_num)

def exteriorTraceAgainst (R : Matrix n n ℂ) : Matrix n n ℂ→L[ℝ]ℝ :=
  transportTraceReal.comp ((LinearMap.mulRight ℝ R).toContinuousLinearMap)

theorem exteriorTraceAgainst_apply (R A : Matrix n n ℂ) :
    exteriorTraceAgainst R A=(A*R).trace.re := rfl

set_option maxHeartbeats 900000 in
theorem exterior_tfim_heat_gibbs_screen_trace (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g : ℝ)
    (t : ℝ) (ht : 0<t) (X Z : SpinCutMatrix (Site L)) (hZ : cutHSNorm Z^2≤1)
    (hX : X∈spinCutAlgebra (B:Set _)) (hXn : ‖X‖≤1)
    (ζ : ℝ) (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    let Q := hamiltonian L b K g
    let hQ := hamiltonian_isHermitian L b K g
    let p := exteriorTFIMRegionalProposal L B
    let Y := NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p) Z
    let D := gibbsSourceScreen Q X-X
    let P := Real.exp (exteriorClockLocalExponent K g*(exteriorClockSize B.card ζ)^2)
    let R := ζ+(2*sechExpMoment Real.pi)^2*Real.sqrt (2*(P*Real.sqrt (1/(Real.exp 1*t))))
    |(D*(Y*Yᴴ)).trace.re|≤R ∧ |(D*(Yᴴ*Y)).trace.re|≤R := by
  intro Q hQ p Y D P R
  have hp (i : B×Fin 3) : (p i).IsHermitian := pauliProposals_isHermitian L _
  have hn (i : B×Fin 3) : ‖p i‖≤1 := norm_pauliProposals_spectral_le ..
  have hw : cutHSNorm Y^2≤1 :=
    (exterior_parent_heat_hs_contraction hQ p hp hn t ht.le Z).trans hZ
  let m := Real.sqrt (1/(Real.exp 1*t))
  have hM (s : ℝ) : ‖heisenbergTime Q X s-X‖≤2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_heisenbergTime_spectral Q X hQ s]
    linarith only [hXn]
  have hbig (i : Bool) (s : ℝ) :
      |((heisenbergTime Q X s-X)*(if i then Y*Yᴴ else Yᴴ*Y)).trace.re|≤2 := by
    have h := mul_le_mul (hM s) hw (sq_nonneg _) (by norm_num : 0≤(2:ℝ))
    rw [mul_one] at h
    cases i
    · exact (exterior_abs_trace_gram_right_le _ Y).trans h
    · exact (exterior_abs_trace_gram_le _ Y).trans h
  have hsmall (i : Bool) (s : ℝ) :
      |((heisenbergTime Q X s-X)*(if i then Y*Yᴴ else Yᴴ*Y)).trace.re|≤
        ζ+(P*m)*Real.exp (2*Real.pi*|s|) := by
    have A := exterior_tfim_heat_clock_trace L B b K g s t ht X Z hZ hX hXn ζ hζ hζ₁
    have he : Real.exp (exteriorClockLocalExponent K g*(exteriorClockSize B.card ζ)^2+2*Real.pi*|s|)*m
        =(P*m)*Real.exp (2*Real.pi*|s|) := by unfold P;rw [Real.exp_add];ring
    have hI := add_le_add (le_refl ζ) he.le
    cases i
    · exact A.2.trans hI
    · exact A.1.trans hI
  have hboth (i : Bool) : |(D*(if i then Y*Yᴴ else Yᴴ*Y)).trace.re|≤R := by
    let T := exteriorTraceAgainst (if i then Y*Yᴴ else Yᴴ*Y)
    change |T (gibbsSourceScreen Q X-X)|≤_
    apply exterior_test_gibbs_source_of_history hQ T X ζ (Real.sqrt (2*(P*m))) Real.pi hζ.le
      (Real.sqrt_nonneg _) Real.pi_pos.le (by linarith only [Real.pi_pos])
    intro s
    rw [exteriorTraceAgainst_apply]
    exact exterior_interpolate_exponential_history (by unfold P m;positivity) hζ.le (hbig i s) (hsmall i s)
  exact ⟨hboth true,hboth false⟩

end TFIMCKG
