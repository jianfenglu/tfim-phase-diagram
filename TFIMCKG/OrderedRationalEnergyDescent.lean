module
public import TFIMCKG.OrderedReferenceRationalProductLaw
public import TFIMCKG.OrderedPhysicalFiniteActionSplit
public import Mathlib.Topology.Order.LiminfLimsup

/-! The physical energy is a measurable function of rational spin
coordinates. The value off the physical finite-jump support is its
limsup extension, and does not affect any registered measure. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval NNReal NNRat ENNReal

def orderedRationalMeshTime (M : ℕ) (i : Fin (M+1)) : OrderedWorldlineRationalTime :=
  ⟨(i.val:ℚ≥0)/((M:ℚ≥0)+1),(div_lt_one (by positivity)).mpr (by exact_mod_cast i.isLt)⟩

theorem orderedRationalMeshTime_real (M : ℕ) (i : Fin (M+1)) :
    ((orderedRationalMeshTime M i).1:ℝ)=orderedWorldlineStepTime M i := by
  unfold orderedRationalMeshTime orderedWorldlineStepTime
  push_cast
  rfl

variable {V E H : Type} [Fintype E] [Fintype H]

def orderedRationalSpinMeshAverage (M : ℕ) (F : OrderedWorldlineRationalTime→ℝ) : ℝ :=
  (∑ i : Fin (M+1),F (orderedRationalMeshTime M i))/((M:ℝ)+1)

def orderedRationalWorldlineMeshEnergy (M : ℕ) (s d : E→V) (h : H→V)
    (K : ℝ) (ext : H→ℝ→Bool) (X : V×OrderedWorldlineRationalTime→Bool) : ℝ :=
  K*((∑ e,orderedRationalSpinMeshAverage M (fun t=>spin (X (s e,t))*spin (X (d e,t))))+
     (∑ j,orderedRationalSpinMeshAverage M (fun t=>spin (X (h j,t))*spin (ext j (t.1:ℝ)))))

def orderedRationalWorldlineEnergy (s d : E→V) (h : H→V)
    (K : ℝ) (ext : H→ℝ→Bool) (X : V×OrderedWorldlineRationalTime→Bool) : ℝ :=
  Filter.limsup (fun M=>orderedRationalWorldlineMeshEnergy M s d h K ext X) atTop

theorem orderedRationalWorldlineEnergy_measurable (s d : E→V) (h : H→V)
    (K : ℝ) (ext : H→ℝ→Bool) :
    Measurable (orderedRationalWorldlineEnergy s d h K ext) := by
  have hS (x : V×OrderedWorldlineRationalTime) :
      Measurable (fun X : V×OrderedWorldlineRationalTime→Bool=>spin (X x)) :=
    (measurable_of_countable spin).comp (measurable_pi_apply x)
  apply Measurable.limsup
  intro M
  unfold orderedRationalWorldlineMeshEnergy orderedRationalSpinMeshAverage
  apply Measurable.const_mul
  refine Measurable.add (Finset.measurable_sum _ (fun e _=>?_)) (Finset.measurable_sum _ (fun j _=>?_))
  · exact (Finset.measurable_sum _ (fun i _=>(hS (s e,orderedRationalMeshTime M i)).mul
      (hS (d e,orderedRationalMeshTime M i)))).div_const _
  · exact (Finset.measurable_sum _ (fun i _=>(hS (h j,orderedRationalMeshTime M i)).mul_const
      (spin (ext j ((orderedRationalMeshTime M i).1:ℝ))))).div_const _

/-- Exact almost-sure energy registration applies pointwise to every
finite-jump spin configuration and finite-jump fixed outer collar. -/
theorem orderedRationalWorldlineEnergy_read (s d : E→V) (h : H→V) (K : ℝ)
    (ext : H→ℝ→Bool) (X : V→ℝ→Bool)
    (hX : ∀ x,OrderedFiniteJump (fun t=>spin (X x t)))
    (hExt : ∀ j,OrderedFiniteJump (fun t=>spin (ext j t))) :
    orderedRationalWorldlineEnergy s d h K ext (orderedWorldlineRationalRead X) =
      orderedWorldlineSignedEnergy s d h K X ext := by
  have hs (b : Bool) : |spin b|=1 := by cases b <;> norm_num [spin]
  have he (e : E) := orderedWorldline_meshAverage_tendsto
    (fun t=>spin (X (s e) t)*spin (X (d e) t)) 1 (fun _=>by simp [abs_mul,hs])
    (orderedFiniteJump_mul (hX (s e)) (hX (d e)))
  have hc (j : H) := orderedWorldline_meshAverage_tendsto
    (fun t=>spin (X (h j) t)*spin (ext j t)) 1 (fun _=>by simp [abs_mul,hs])
    (orderedFiniteJump_mul (hX (h j)) (hExt j))
  have hT := ((tendsto_finsetSum Finset.univ (fun (e : E) _=>he e)).add
    (tendsto_finsetSum Finset.univ (fun (j : H) _=>hc j))).const_mul K
  have hL : Tendsto (fun M=>orderedRationalWorldlineMeshEnergy M s d h K ext
      (orderedWorldlineRationalRead X)) atTop
      (𝓝 (orderedWorldlineSignedEnergy s d h K X ext)) := by
    simpa only [orderedRationalWorldlineMeshEnergy,orderedRationalSpinMeshAverage,
      orderedWorldlineRationalRead,orderedRationalMeshTime_real,orderedWorldlineSignedEnergy] using hT
  exact hL.limsup_eq

end TFIMCKG
