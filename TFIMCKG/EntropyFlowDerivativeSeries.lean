module
public import TFIMCKG.EntropyFlowHermitianActual
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Interchange of the entropy directional derivative with the actual
summable regional operator expansion. This is a bounded linear pairing,
not a uniform differentiation of a series of entropy functions. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped BigOperators

theorem entropyFlow_derivative_of_operator_series
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q : Type*} [Fintype q]
    (F : E×E→ℝ) (Y Ω : ℝ→E) {s : Set ℝ} {t : ℝ}
    (T : q→ℕ→(E→L[ℂ]E)) (W : E→L[ℂ]E)
    (hT : ∀x,Summable (T x))
    (D : (E×E)→L[ℝ]ℝ)
    (hD : HasFDerivAt F D (Y t,Ω t))
    (hY : HasDerivWithinAt Y (((∑ x,∑'j,T x j)+W) (Y t)) s t)
    (hΩ : HasDerivWithinAt Ω (((∑ x,∑'j,T x j)+W) (Ω t)) s t)
    (hRot : D (W (Y t),W (Ω t))=0) :
    HasDerivWithinAt (fun u=>F (Y u,Ω u))
      (∑x,∑'j,D (T x j (Y t),T x j (Ω t))) s t ∧
    ∀x,Summable (fun j=>D (T x j (Y t),T x j (Ω t))) := by
  let R : (E→L[ℂ]E)→L[ℝ](E→L[ℝ]E) := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  let eval (y : E) : (E→L[ℂ]E)→L[ℝ]E := (ContinuousLinearMap.apply ℝ E y).comp R
  let B : (E→L[ℂ]E)→L[ℝ]ℝ := D.comp ((eval (Y t)).prod (eval (Ω t)))
  have hB (A : E→L[ℂ]E) : B A=D (A (Y t),A (Ω t)) := rfl
  have hd := hD.comp_hasDerivWithinAt t (hY.prodMk hΩ)
  have hD' : HasDerivWithinAt (fun u=>F (Y u,Ω u)) (B ((∑x,∑'j,T x j)+W)) s t := hd
  have hBW : B W=0 := hRot
  rw [map_add,hBW,add_zero,map_sum] at hD'
  have hMap (x : q) : B (∑'j,T x j)=∑'j,D (T x j (Y t),T x j (Ω t)) := by
    rw [B.map_tsum (hT x)]
    rfl
  simp only [hMap] at hD'
  refine ⟨hD',?_⟩
  intro x
  exact (hT x).mapL B

theorem entropyFlow_derivative_expand_finite_pairs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q a : Type*} [Fintype q] [Fintype a]
    (D : (E×E)→L[ℝ]ℝ) (S : q→ℕ→E×E) (P : q→ℕ→a→E×E)
    (hP : ∀x j,S x j=∑k,P x j k) :
    (∑x,∑'j,D (S x j))=∑x,∑'j,∑k,D (P x j k) := by
  simp only [hP,map_sum]

end TFIMCKG
