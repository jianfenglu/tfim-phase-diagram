module
public import TFIMCKG.OrderedActualRationalLocalKernel
public import TFIMCKG.OrderedSparseActualSignedDLR

/-! Rational encoding of the literal integrated sparse tilt. The
bounded extension off finite-jump paths is not used for any exact
physical energy or observable. The sum retains occurrence labels. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal BigOperators Topology Interval

variable {V : Type}

def orderedRationalSpinColumn (X : OrderedRationalRodArray V) (x : V) : ℝ :=
  max (-1) (min 1 (Filter.limsup
    (fun M=>orderedRationalSpinMeshAverage M (fun t=>spin (X (x,t)))) atTop))

theorem orderedRationalSpinColumn_measurable (x : V) :
    Measurable (fun X : OrderedRationalRodArray V=>orderedRationalSpinColumn X x) := by
  unfold orderedRationalSpinColumn
  apply measurable_const.max
  apply measurable_const.min
  apply Measurable.limsup
  intro M
  unfold orderedRationalSpinMeshAverage
  apply Measurable.div_const
  exact Finset.measurable_sum _ (fun i _=>(measurable_of_countable spin).comp (measurable_pi_apply _))

theorem orderedRationalSpinColumn_abs_le (X : OrderedRationalRodArray V) (x : V) :
    |orderedRationalSpinColumn X x|≤1 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem orderedPhysicalSpinColumn_abs_le (f : ℝ→Bool) :
    |∫t in (0:ℝ)..1,spin (f t)|≤1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1) (C:=1)
    (f:=fun t=>spin (f t)) (fun t _=>by cases f t <;> norm_num [Real.norm_eq_abs,spin])
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using h

theorem orderedRationalSpinColumn_read (P : V→ℝ→Bool) (x : V)
    (h : OrderedFiniteJump (fun t=>spin (P x t))) :
    orderedRationalSpinColumn (orderedWorldlineRationalRead P) x =
      ∫t in (0:ℝ)..1,spin (P x t) := by
  have hT : Tendsto (fun M=>orderedRationalSpinMeshAverage M
      (fun t=>spin (orderedWorldlineRationalRead P (x,t)))) atTop
      (𝓝 (∫t in (0:ℝ)..1,spin (P x t))) := by
    simpa only [orderedRationalSpinMeshAverage,orderedWorldlineRationalRead,
      orderedWorldlineMeshAverage,orderedRationalMeshTime_real] using
      orderedWorldline_meshAverage_tendsto (fun t=>spin (P x t)) 1
        (fun t=>by cases P x t <;> norm_num [spin]) h
  obtain ⟨hl,hu⟩ := abs_le.mp (orderedPhysicalSpinColumn_abs_le (P x))
  unfold orderedRationalSpinColumn
  rw [hT.limsup_eq,min_eq_right hu,max_eq_right hl]

def orderedRationalSparseTilt (k : ℕ) (pos : Fin k→V) (t : ℝ)
    (X : OrderedRationalRodArray V) : ℝ :=
  Real.exp (t*∑ j,orderedRationalSpinColumn X (pos j))

theorem orderedRationalSparseTilt_measurable (k : ℕ) (pos : Fin k→V) (t : ℝ) :
    Measurable (orderedRationalSparseTilt k pos t) :=
  Real.measurable_exp.comp ((Finset.measurable_sum _ fun j _=>
    orderedRationalSpinColumn_measurable (pos j)).const_mul t)

theorem orderedRationalSparseTilt_bound (k : ℕ) (pos : Fin k→V) (t : ℝ)
    (X : OrderedRationalRodArray V) :
    |orderedRationalSparseTilt k pos t X|≤Real.exp (|t| *(k:ℝ)) :=
  by
    unfold orderedRationalSparseTilt
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
        (fun i _=>orderedRationalSpinColumn_abs_le X (pos i))))

theorem orderedRationalSparseTilt_read (k : ℕ) (pos : Fin k→V) (t : ℝ)
    (P : V→ℝ→Bool) (h : ∀ j,OrderedFiniteJump (fun s=>spin (P (pos j) s))) :
    orderedRationalSparseTilt k pos t (orderedWorldlineRationalRead P) =
      Real.exp (t*∑ j,∫s in (0:ℝ)..1,spin (P (pos j) s)) := by
  unfold orderedRationalSparseTilt
  congr 2
  exact Finset.sum_congr rfl (fun j _=>orderedRationalSpinColumn_read P (pos j) (h j))

end TFIMCKG
