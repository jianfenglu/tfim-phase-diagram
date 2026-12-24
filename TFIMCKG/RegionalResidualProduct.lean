module
public import TFIMCKG.RegionalScaleClock
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The product of the actual regional channels, Corollary 5.9. Stripping
the earlier factors uses approximate absorption with the latest factor
only; no commutation of different channels is presumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra BigOperators Topology

/-- Exact radii in d=2: the manuscript's ceiling is redundant for integer
radii. -/
def regionalExpansionScale (r₀ : ℕ) : ℕ→ℕ
  | 0=>r₀
  | n+1=>(regionalExpansionScale r₀ n)^5

theorem regionalExpansionScale_lower (r₀ : ℕ) (hr : 2≤r₀) (n : ℕ) : n+2≤regionalExpansionScale r₀ n := by
  induction n with
  | zero=>exact hr
  | succ n ih=>
    let r := regionalExpansionScale r₀ n
    have hr' : 2≤r := by dsimp [r]; omega
    have hsq : r+1≤r^2 := by nlinarith [Nat.mul_le_mul_right r hr']
    have hp : r^2≤r^5 := Nat.pow_le_pow_right (by omega) (by decide)
    exact (Nat.succ_le_succ ih).trans (hsq.trans hp)

/-- Composition is ordered with the newest regional channel outermost. -/
def regionalResidualIterate {E : Type*} (Φ : ℕ→E→E) (o : E) : ℕ→E
  | 0=>o
  | n+1=>Φ n (regionalResidualIterate Φ o n)

theorem regionalResidualIterate_norm {E : Type*} [SeminormedAddCommGroup E] (Φ : ℕ→E→E)
    (hΦ : ∀k X,‖Φ k X‖≤‖X‖) (o : E) (k : ℕ) : ‖regionalResidualIterate Φ o k‖≤‖o‖ := by
  induction k with
  | zero=>rfl
  | succ k ih=>exact (hΦ k _).trans ih

/-- Strip the latest j factors from the true channel product at linear,
not exponential, cost in their number. -/
theorem regionalResidual_strip {E : Type*} [SeminormedAddCommGroup E] (Φ : ℕ→E→E)
    (hΦ : ∀k X,‖Φ k X‖≤‖X‖) (o : E) (j : ℕ) (ε : ℝ) (hε : 0≤ε)
    (habs : ∀k,k<j → ∀ X, ‖Φ j (Φ k X)-Φ j X‖≤ε*‖X‖) :
    ∀ k,k≤j → ‖Φ j (regionalResidualIterate Φ o k)-Φ j o‖≤(k:ℝ)*ε*‖o‖ := by
  intro k
  induction k with
  | zero=>simp [regionalResidualIterate]
  | succ k ih=>
    intro hk; let V := regionalResidualIterate Φ o k
    have hΔ := (habs k (by omega) V).trans (mul_le_mul_of_nonneg_left (regionalResidualIterate_norm Φ hΦ o k) hε)
    calc
      _ ≤ ‖Φ j (Φ k V)-Φ j V‖+‖Φ j V-Φ j o‖ := norm_sub_le_norm_sub_add_norm_sub .. 
      _ ≤ ε*‖o‖+(k:ℝ)*ε*‖o‖ := add_le_add hΔ (ih (by omega))
      _ = _ := by push_cast; ring

/-- Physical channel at the exact manuscript time on the j-th ball. -/
def regionalResidualChannel {L : ℕ} (b : Boundary) (K g A : ℝ) (x : Site L) (r₀ j : ℕ) :=
  let r := regionalExpansionScale r₀ j
  tfimRegionalSemigroupCP L b K g (spinLightConeBall b x r)
    (Real.exp (A*(1+(r:ℝ))^4)) (Real.exp_pos _).le

theorem regionalResidualChannel_norm {L : ℕ} (b : Boundary) (K g A : ℝ) (x : Site L) (r₀ j : ℕ)
    (X : SpinCutMatrix (Site L)) : ‖regionalResidualChannel b K g A x r₀ j X‖≤‖X‖ := by
  let B := spinLightConeBall b x (regionalExpansionScale r₀ j)
  let t := Real.exp (A*(1+((regionalExpansionScale r₀ j:ℕ):ℝ))^4)
  let H := hamiltonian_isHermitian L b K g
  let Φ := regionalResidualChannel b K g A x r₀ j
  let p (a : B×Fin 3) := pauliProposals L (a.1.1,a.2)
  have hu := gaussianRegionalSemigroupCP_unital H p (fun _ => pauliProposals_isHermitian L _) t (Real.exp_pos _).le
  have h := entropyCanonicalKraus_of_unital_cp Φ hu
  rw [show regionalResidualChannel b K g A x r₀ j X=entropyKrausChannel (entropyCanonicalKraus Φ.toLinearMap) X from h.1 X]
  exact regionalKraus_norm_le _ h.2 X

/-- Physical, absolutely convergent residual decomposition from regional
relaxation on the source (Proposition 5.7) and pairwise channel absorption
(Lemma 5.8). Both analytic inputs are explicit; the residual decay and
infinite telescope are conclusions, not hypotheses. -/
theorem tfimRegional_residual_decomposition (L : ℕ) (b : Boundary) (K g A c : ℝ) (hc : 0<c) (x : Site L)
    (r₀ : ℕ) (hr : 2≤r₀) (o : SpinCutMatrix (Site L)) (D E : ℝ) (hD : 0≤D) (hE : 0≤E) :
    let R := regionalExpansionScale r₀
    let Φ j := (regionalResidualChannel b K g A x r₀ j : SpinCutMatrix (Site L)→SpinCutMatrix (Site L))
    let O := regionalResidualIterate Φ o
    (∀ j,‖Φ j o‖≤D*Real.exp (-c*(R j:ℝ))) →
    (∀ j k,k<j → ∀ X, ‖Φ j (Φ k X)-Φ j X‖≤(E*Real.exp (-c*(R j:ℝ)))*‖X‖) →
    (∀j, ‖O (j+1)‖≤(D+(j:ℝ)*E*‖o‖)*Real.exp (-c*(R j:ℝ))) ∧
    Summable (fun j=>‖O j‖) ∧ HasSum (fun j=>O j-Φ j (O j)) o := by
  intro R Φ O hmix habs
  have hb (j : ℕ) : ‖O (j+1)‖≤(D+(j:ℝ)*E*‖o‖)*Real.exp (-c*(R j:ℝ)) := by
    have hh := regionalResidual_strip Φ (regionalResidualChannel_norm b K g A x r₀) o j
      (E*Real.exp (-c*(R j:ℝ))) (by positivity) (habs j) j le_rfl
    calc
      _ ≤ ‖Φ j (O j)-Φ j o‖+‖Φ j o‖ := norm_le_norm_sub_add ..
      _ ≤ _ := add_le_add hh (hmix j)
      _ = _ := by ring
  have hsum : Summable (fun j=>‖O j‖) := by
    apply (summable_nat_add_iff 1).mp
    have f₀ := (Real.summable_pow_mul_exp_neg_nat_mul 0 hc).mul_left D
    have f₁ := (Real.summable_pow_mul_exp_neg_nat_mul 1 hc).mul_left (E*‖o‖)
    refine (f₀.add f₁).of_nonneg_of_le (fun _=>norm_nonneg _) ?_
    intro j
    have hrj : (j:ℝ)≤(R j:ℝ) := by exact_mod_cast (show j≤R j by have hh:=regionalExpansionScale_lower r₀ hr j; dsimp [R]; omega)
    calc
      _ ≤ _ := hb j
      _ ≤ (D+(j:ℝ)*E*‖o‖)*Real.exp (-c*(j:ℝ)) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hrj (neg_nonpos.mpr hc.le))) (by positivity)
      _ = _ := by simp only [pow_zero,pow_one,one_mul]; ring
  have hO := tendsto_zero_iff_norm_tendsto_zero.mpr hsum.tendsto_atTop_zero
  have hsumΔ : Summable (fun j=>‖O j-Φ j (O j)‖) := ((hsum.add ((summable_nat_add_iff 1).mpr hsum))).of_nonneg_of_le
    (fun _=>norm_nonneg _) (fun j=>norm_sub_le (O j) (O (j+1)))
  refine ⟨hb,hsum,(hasSum_iff_tendsto_nat_of_summable_norm hsumΔ).mpr ?_⟩
  have htel (n : ℕ) : ∑j∈Finset.range n,(O j-Φ j (O j))=o-O n := by
    induction n with
    | zero=>simp [O,regionalResidualIterate]
    | succ n ih=>rw [Finset.sum_range_succ,ih]; change o-O n+(O n-O (n+1))=o-O (n+1); abel
  simp_rw [htel]; simpa using (tendsto_const_nhds (x:=o)).sub hO

end TFIMCKG
