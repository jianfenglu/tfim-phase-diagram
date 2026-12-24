module
public import TFIMCKG.ExteriorClockFiniteModes
public import TFIMCKG.ExteriorContourSpectrum

/-! Matrix-valued form of the manuscript's finite-exponential strip
lemma. Entrywise summation preserves the same constant exactly. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped BigOperators Matrix MatrixOrder ComplexOrder

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

def exteriorClockSignalSum (ω : ι→ℝ) (A : ι→Matrix n n ℂ) (w : ℂ) : Matrix n n ℂ :=
  ∑ j, Complex.exp (Complex.I*w*(ω j:ℂ)) • A j

theorem exterior_clock_matrix_defect (ω : ι→ℝ) (A : ι→Matrix n n ℂ) (v : ℝ) (k l : n) :
    (exteriorClockSignalSum ω A v - exteriorClockSignalSum ω A ((v:ℂ)-Complex.I/2)) k l =
    exteriorClockDefect ω (fun j=>A j k l) v := by
  unfold exteriorClockSignalSum exteriorClockDefect exteriorClockMode
  simp only [Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [show Complex.I * ((v:ℂ)-Complex.I/2)*(ω j:ℂ) =
    Complex.I*(v:ℂ)*(ω j:ℂ)+(ω j:ℂ)/2 by linear_combination (-((ω j:ℂ)/2))*Complex.I_mul_I,
    Complex.exp_add]
  ring

theorem exterior_clock_matrix_increment (ω : ι→ℝ) (A : ι→Matrix n n ℂ) (t v : ℝ) (k l : n) :
    (exteriorClockSignalSum ω A ((v+t:ℝ):ℂ) - exteriorClockSignalSum ω A v) k l =
    exteriorClockDampedIncrement ω (fun j=>A j k l) t 0 v := by
  unfold exteriorClockSignalSum exteriorClockDampedIncrement exteriorClockMode
  simp only [Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  norm_num [max_self]
  push_cast
  rw [show Complex.I * ((v:ℂ)+(t:ℂ))*(ω j:ℂ) =
    Complex.I*(v:ℂ)*(ω j:ℂ)+Complex.I*(t:ℂ)*(ω j:ℂ) by ring,Complex.exp_add]
  ring

theorem exterior_clock_matrix_sq (ω : ι→ℝ) (A : ι→Matrix n n ℂ) (t : ℝ) :
    (∫ v in Icc (-1:ℝ) 1, cutHSNorm
      (exteriorClockSignalSum ω A ((v+t:ℝ):ℂ)-exteriorClockSignalSum ω A v)^2) ≤
    (exteriorClockStripConstant t)^2*
      (∫ v : ℝ, exteriorClockSech v*cutHSNorm
        (exteriorClockSignalSum ω A v-exteriorClockSignalSum ω A ((v:ℂ)-Complex.I/2))^2) := by
  have hL (i j : n) : IntegrableOn
      (fun v=>‖exteriorClockDampedIncrement ω (fun k=>A k i j) t 0 v‖^2)
      (Icc (-1:ℝ) 1) :=
    (by unfold exteriorClockDampedIncrement exteriorClockMode; fun_prop :
      Continuous (fun v=>‖exteriorClockDampedIncrement ω (fun k=>A k i j) t 0 v‖^2)).continuousOn.integrableOn_compact isCompact_Icc
  have hR (i j : n) : Integrable (fun v : ℝ =>
      exteriorClockSech v*‖exteriorClockDefect ω (fun k=>A k i j) v‖^2) := by
    let c (k : ι) := A k i j
    let f := exteriorClockDefect ω c
    let M := ∑ k, ‖(1-Complex.exp ((ω k:ℂ)/2))*c k‖
    have hf : StronglyMeasurable f := (by unfold f exteriorClockDefect exteriorClockMode; fun_prop :
      Continuous f).stronglyMeasurable
    have hw := exterior_clock_weighted_memLp f hf M (Finset.sum_nonneg fun _ _=>norm_nonneg _)
      (exterior_clock_defect_bdd ω c)
    simpa only [exterior_clock_weighted_sq] using hw.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  simp only [cutHSNorm_sq,gaussianHSNormSq,exterior_clock_matrix_defect,exterior_clock_matrix_increment,
    Finset.mul_sum]
  rw [integral_finsetSum,integral_finsetSum,Finset.mul_sum]
  · apply Finset.sum_le_sum
    intro i _
    rw [integral_finsetSum,integral_finsetSum,Finset.mul_sum]
    · exact Finset.sum_le_sum fun j _=>exterior_clock_finite_sq ω (fun k=>A k i j) t
    · exact fun j _=>hR i j
    · exact fun j _=>hL i j
  · exact fun i _=>integrable_finsetSum _ fun j _=>hR i j
  · exact fun i _=>integrable_finsetSum _ fun j _=>hL i j

theorem exterior_actual_contour_strip_sq (Q A : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (r : FaithfulDensityMatrix n) (t : ℝ) :
    (∫ v in Icc (-1:ℝ) 1, cutHSNorm
      (exteriorContourSignal Q A r ((v+t:ℝ):ℂ)-exteriorContourSignal Q A r v)^2) ≤
    (exteriorClockStripConstant t)^2*
      (∫ v : ℝ, exteriorClockSech v*cutHSNorm
        (exteriorContourSignal Q A r v-exteriorContourSignal Q A r ((v:ℂ)-Complex.I/2))^2) := by
  let U := (exteriorEigenbasis r:Matrix n n ℂ)
  let V := (hQ.eigenvectorUnitary:Matrix n n ℂ)
  let R (i : n) := Real.log (exteriorEigenvalues r i)
  let Y := CFC.sqrt r.matrix
  let ω (p : n × n × n × n) :=
    R p.2.2.2+hQ.eigenvalues p.2.2.1-hQ.eigenvalues p.2.1-R p.1
  let B (p : n × n × n × n) :=
    exteriorRankOne U p.2.2.2*exteriorRankOne V p.2.2.1*A*
      exteriorRankOne V p.2.1*exteriorRankOne U p.1*Y
  have hF (w : ℂ) : exteriorContourSignal Q A r w=exteriorClockSignalSum ω B w := by
    rw [exterior_contour_finite_exponential hQ]
    simp only [exteriorClockSignalSum,Fintype.sum_prod_type]
    rfl
  simp_rw [hF]
  exact exterior_clock_matrix_sq ω B t

end TFIMCKG
