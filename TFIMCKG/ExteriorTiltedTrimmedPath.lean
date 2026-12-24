module
public import TFIMCKG.ExteriorTiltedDefectODE
public import TFIMCKG.ExteriorSourceSuperposition

/-! The literal truncated interpolation of A (6.4). It maps every
terminal exterior tilt to the exact earlier tilt. The only geometric
premise here is support of the frozen source terms on the initial
exterior; the tilt F itself is never norm capped. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n q : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype q] [DecidableEq q]

def exteriorTiltTrimHamiltonian
    (J : Finset q) (K : q→ℝ→Matrix n n ℂ) (F : Matrix n n ℂ) (b u : ℝ) : Matrix n n ℂ :=
  F+∑ x,if x∈J then K x u else K x b

theorem exterior_tilt_trim_hermitian
    (J : Finset q) (K : q→ℝ→Matrix n n ℂ) (F : Matrix n n ℂ) (b u : ℝ)
    (hF : F.IsHermitian) (hK : ∀x s,(K x s).IsHermitian) :
    (exteriorTiltTrimHamiltonian J K F b u).IsHermitian := by
  unfold exteriorTiltTrimHamiltonian
  apply hF.add
  change IsSelfAdjoint _
  apply isSelfAdjoint_sum
  intro x _
  by_cases hx : x∈J <;> simp only [hx,ite_true,ite_false] <;> exact hK _ _

theorem exterior_tilt_trim_endpoint
    (J : Finset q) (K : q→ℝ→Matrix n n ℂ) (F : Matrix n n ℂ) (b : ℝ) :
    exteriorTiltTrimHamiltonian J K F b b=(∑ x,K x b)+F := by
  unfold exteriorTiltTrimHamiltonian
  simp only [ite_self,add_comm]

theorem exterior_tilt_trim_initial_field
    (J : Finset q) (K : q→ℝ→Matrix n n ℂ) (F : Matrix n n ℂ)
    (D : Subalgebra ℂ (Matrix n n ℂ)) (a b : ℝ)
    (hF : F∈D) (hK : ∀x∉J,K x b-K x a∈D) :
    let F' := F+∑ x,if x∈J then 0 else K x b-K x a
    F'∈D ∧ exteriorTiltTrimHamiltonian J K F b a=(∑ x,K x a)+F' := by
  intro F'
  refine ⟨D.add_mem hF (D.sum_mem ?_),?_⟩
  · intro x _
    by_cases hx : x∈J
    · simp [hx]
    · simpa only [hx,ite_false] using hK x hx
  · unfold exteriorTiltTrimHamiltonian F'
    have h : (∑x,if x∈J then K x a else K x b) =
        (∑ x,K x a)+(∑x,if x∈J then 0 else K x b-K x a) := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x∈J <;> simp [hx] <;> abel
    rw [h]; abel

theorem exterior_tilt_trim_derivative
    (J : Finset q) (K X : q→ℝ→Matrix n n ℂ) (F : Matrix n n ℂ)
    (b u : ℝ) (hK : ∀x∈J,HasDerivAt (K x) (X x u) u) :
    HasDerivAt (exteriorTiltTrimHamiltonian J K F b) (∑x,if x∈J then X x u else 0) u := by
  unfold exteriorTiltTrimHamiltonian
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro x _
  by_cases hx : x∈J
  · simpa only [hx,ite_true] using hK x hx
  · simpa only [hx,ite_false] using hasDerivAt_const u (K x b)

theorem exterior_tilt_trim_derivative_normalized
    (J : Finset q) (K X : q→ℝ→Matrix n n ℂ) (F : Matrix n n ℂ)
    (b u : ℝ) (hF : F.IsHermitian) (hK : ∀x s,(K x s).IsHermitian)
    (hX : ∀x∈J,HasDerivAt (K x) (X x u) u) :
    let Q := exteriorTiltTrimHamiltonian J K F b
    let hQ s := exterior_tilt_trim_hermitian J K F b s hF hK
    let Ω s := gaussianVectorizeEquiv n (gibbsSqrt (Q s) (hQ s))
    HasDerivAt Ω ((∑x,exteriorNormalizedGibbsSource (hQ u)
      (if x∈J then X x u else 0)) (Ω u)) u := by
  intro Q hQ Ω
  have hh := exterior_gibbs_vector_path_hasDerivAt Q hQ
    (∑x,if x∈J then X x u else 0) u (exterior_tilt_trim_derivative J K X F b u hX)
  rwa [exterior_normalized_source_sum] at hh

end TFIMCKG
