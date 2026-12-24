module
public import TFIMCKG.OrderedPoissonWorldlineRiemann

/-! The two actual increasing tests used in the ordered DLR argument:
time-zero spin and exponentiated sparse line-field. Their limits are
the actual observations, not independent continuum registrations. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval

variable {V E H Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype E] [Fintype H]
variable [m₀ : MeasurableSpace Ω]

private theorem orderedDLR_abs_spin (b : Bool) : |spin b|=1 := by cases b <;> norm_num [spin]

def orderedPoissonPhysicalSpinRiemann (ν : Measure (OrderedPoissonWorldlineSample V)) (x : V) :
    OrderedWorldlineRawTestRiemann ν orderedPoissonWorldlinePath
      (fun (M : ℕ) (a : SpinConfig (GraphFKVertex V M))=>spin (a (x,0)))
      (fun w=>spin (orderedPoissonWorldlinePath w x 0)) := by
  have he (M : ℕ) (w : OrderedPoissonWorldlineSample V) :
      spin (orderedWorldlineRead orderedPoissonWorldlinePath M w (x,0)) =
        spin (orderedPoissonWorldlinePath w x 0) := by
    simp [orderedWorldlineRead,orderedWorldlineStepTime]
  have hm : Measurable (fun w : OrderedPoissonWorldlineSample V =>
      spin (orderedPoissonWorldlinePath w x 0)) :=
    (measurable_of_countable spin).comp (orderedPoissonWorldlinePath_measurable x 0)
  refine ⟨1,by norm_num,fun M=>?_,hm,fun M=>?_,?_⟩
  · simpa only [he M] using hm
  · exact ae_of_all _ (fun _=>by rw [orderedDLR_abs_spin])
  · exact ae_of_all _ (fun w=>by simpa only [he] using
      (tendsto_const_nhds (x:=spin (orderedPoissonWorldlinePath w x 0)) :
        Tendsto (fun _ : ℕ=>spin (orderedPoissonWorldlinePath w x 0)) atTop _))

def orderedPoissonPhysicalSparseTilt (k : ℕ) (pos : Fin k→V) (u : ℝ)
    (w : OrderedPoissonWorldlineSample V) : ℝ :=
  Real.exp (u * ∑ j,∫ t in (0:ℝ)..1,spin (orderedPoissonWorldlinePath w (pos j) t))

theorem orderedPoissonPhysicalSparseTilt_tendsto (k : ℕ) (pos : Fin k→V) (u : ℝ)
    (w : OrderedPoissonWorldlineSample V) :
    Tendsto (fun M => orderedWorldlineMeshSparseTilt M k pos u
      (orderedWorldlineRead orderedPoissonWorldlinePath M w)) atTop
      (𝓝 (orderedPoissonPhysicalSparseTilt k pos u w)) := by
  have h (j : Fin k) := orderedWorldline_meshAverage_tendsto
    (fun t=>spin (orderedPoissonWorldlinePath w (pos j) t)) 1
    (fun _=>by rw [orderedDLR_abs_spin]) (orderedPoissonWorldline_spin_finiteJump w (pos j))
  have hN := (tendsto_finsetSum Finset.univ (fun (j : Fin k) _=>h j)).const_mul u
  apply ((Real.continuous_exp.continuousAt).tendsto.comp hN).congr'
  apply Eventually.of_forall
  intro M
  simp only [Function.comp_apply,orderedWorldlineMeshSparseTilt,orderedWorldlineRead]
  congr 1
  rw [← Finset.sum_div]
  ring

def orderedPoissonPhysicalSparseRiemann (ν : Measure (OrderedPoissonWorldlineSample V))
    (k : ℕ) (pos : Fin k→V) (u : ℝ) :
    OrderedWorldlineRawTestRiemann ν orderedPoissonWorldlinePath
      (fun M=>orderedWorldlineMeshSparseTilt M k pos u) (orderedPoissonPhysicalSparseTilt k pos u) := by
  have hm (M : ℕ) : Measurable (fun w =>
      orderedWorldlineMeshSparseTilt M k pos u (orderedWorldlineRead orderedPoissonWorldlinePath M w)) :=
    (measurable_of_countable (orderedWorldlineMeshSparseTilt M k pos u)).comp (orderedPoissonWorldlineRead_measurable M)
  have hLim w := orderedPoissonPhysicalSparseTilt_tendsto k pos u w
  have hB (M : ℕ) (w : OrderedPoissonWorldlineSample V) :
      |orderedWorldlineMeshSparseTilt M k pos u (orderedWorldlineRead orderedPoissonWorldlinePath M w)|≤
        Real.exp (|u| *(k:ℝ)) := by
    unfold orderedWorldlineMeshSparseTilt
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have he : u/(M+1:ℝ) * (∑ j : Fin k,∑ i : Fin (M+1),spin
        (orderedWorldlineRead orderedPoissonWorldlinePath M w (pos j,i))) =
      u * ∑ j : Fin k, orderedWorldlineMeshAverage M
        (fun t=>spin (orderedPoissonWorldlinePath w (pos j) t)) := by
      unfold orderedWorldlineRead orderedWorldlineMeshAverage
      rw [← Finset.sum_div]
      ring
    rw [he]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg u)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin k,(1:ℝ) := Finset.sum_le_sum fun j _ =>
        orderedWorldlineMeshAverage_bound _ _ (fun _=>by rw [orderedDLR_abs_spin])
      _ = _ := by simp
  exact ⟨_,(Real.exp_pos _).le,hm,measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr hLim),
    fun M=>ae_of_all _ (hB M),ae_of_all _ hLim⟩

end TFIMCKG
