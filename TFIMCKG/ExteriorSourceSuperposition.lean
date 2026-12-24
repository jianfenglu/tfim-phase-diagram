module
public import TFIMCKG.ExteriorThermalCutFactors

/-! Exact sum of screened, normalized local sources and adjoint symmetry. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem exterior_multiplier_add (e : Bool) (X Y : Matrix n n ℂ) :
    exteriorMultiplier e (X+Y)=exteriorMultiplier e X+exteriorMultiplier e Y := by
  ext1 z
  obtain ⟨Z,rfl⟩ := (gaussianVectorizeEquiv n).surjective z
  change exteriorMultiplier e (X+Y) (gaussianVectorizeEquiv n Z)=
    exteriorMultiplier e X (gaussianVectorizeEquiv n Z)+exteriorMultiplier e Y (gaussianVectorizeEquiv n Z)
  rw [exteriorMultiplier_apply,exteriorMultiplier_apply,exteriorMultiplier_apply]
  cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true,Matrix.mul_add,Matrix.add_mul,map_add]

theorem exterior_multiplier_zero (e : Bool) :
    exteriorMultiplier e (0:Matrix n n ℂ)=0 := by
  have h := exterior_multiplier_norm_le (n:=n) e 0
  rw [norm_zero,norm_le_zero_iff] at h
  exact h

theorem exterior_normalized_source_sum {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    {ι : Type*} [Fintype ι] (X : ι→Matrix n n ℂ) :
    exteriorNormalizedGibbsSource hQ (∑ i,X i)=∑ i,exteriorNormalizedGibbsSource hQ (X i) := by
  let h := fun w=> (gibbsSourceScalar w:ℂ)
  let D (A : Matrix n n ℂ) := bohrMultiplier hQ h A-
    ((((gibbsDensity Q hQ).matrix*A).trace.re:ℝ):ℂ) • (1:Matrix n n ℂ)
  have hd : D (∑ i,X i)=∑ i,D (X i) := by
    unfold D
    rw [bohrMultiplier_sum_input hQ,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
    change _ - ((∑ i,(((gibbsDensity Q hQ).matrix*X i).trace.re):ℝ):ℂ) • _=_
    rw [Complex.ofReal_sum, Finset.sum_smul,Finset.sum_sub_distrib]
  have hl (e : Bool) (A : ι→Matrix n n ℂ) :
      exteriorMultiplier e (∑ i,A i)=∑ i,exteriorMultiplier e (A i) := by
    classical
    generalize Finset.univ (α:=ι)=s
    induction s using Finset.induction_on with
    | empty => simp [exterior_multiplier_zero]
    | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,exterior_multiplier_add,ih]
  unfold exteriorNormalizedGibbsSource
  simp_rw [gibbsSourceScreen_eq_bohr hQ]
  change (-1/4:ℂ) • (exteriorMultiplier true (D (∑ i,X i))+exteriorMultiplier false (D (∑ i,X i))) =
    ∑ i,(-1/4:ℂ) • (exteriorMultiplier true (D (X i))+exteriorMultiplier false (D (X i)))
  rw [hd,hl,hl,←Finset.sum_add_distrib,Finset.smul_sum]

theorem exterior_approx_source_selfadjoint {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (X : Matrix n n ℂ) (hX : X.IsHermitian) (c : ℝ) :
    star (exteriorApproxGibbsSource Q X c)=exteriorApproxGibbsSource Q X c := by
  let D := gibbsSourceScreen Q X-(c:ℂ) • (1:Matrix n n ℂ)
  have hc : IsSelfAdjoint (c:ℂ) := by change star (c:ℂ)=(c:ℂ);simp
  have hD : D.IsHermitian :=
    (exterior_gibbs_source_hermitian hQ hX).sub (Matrix.isHermitian_one.smul hc)
  have ht (a : Bool) : IsSelfAdjoint (exteriorMultiplier a D) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (exteriorMultiplier_symmetric a hD)
  change IsSelfAdjoint ((-1/4:ℂ) • (exteriorMultiplier true D+exteriorMultiplier false D))
  simp only [IsSelfAdjoint,star_smul] at ht ⊢
  rw [show star (exteriorMultiplier true D+exteriorMultiplier false D)=star (exteriorMultiplier true D)+star (exteriorMultiplier false D) from map_add ContinuousLinearMap.adjoint _ _,ht true,ht false]
  congr 1
  have hscalar : (((-1/4:ℝ):ℂ))=(-1/4:ℂ) := by push_cast <;> rfl
  rw [←hscalar]
  simp

theorem exterior_normalized_source_selfadjoint {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    star (exteriorNormalizedGibbsSource hQ X)=exteriorNormalizedGibbsSource hQ X :=
  exterior_approx_source_selfadjoint hQ X hX (((gibbsDensity Q hQ).matrix*X).trace.re)

end TFIMCKG
