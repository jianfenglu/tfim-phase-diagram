module
public import TFIMCKG.OrderedWorldlineFiniteJumpRiemann
public import TFIMCKG.OrderedPhysicalDLRSignedKernel

/-! Physical signed continuum Riemann data, on the just-constructed
actual common Poisson spin path, for arbitrary finite-jump collar paths.
Finite arrays have finite jumps everywhere, so the limits here hold
pointwise before passing to any Gibbs tilt or conditional law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval

variable {V E H : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype E] [Fintype H]

private theorem orderedWorldline_abs_spin (b : Bool) : |spin b|=1 := by cases b <;> norm_num [spin]

/-- Each fixed realization has no spin jump away from its own finite
marked times. No probabilistic estimate or conditioning is needed. -/
theorem orderedPoissonWorldline_spin_finiteJump (w : OrderedPoissonWorldlineSample V) (x : V) :
    OrderedFiniteJump (fun t=>spin (orderedPoissonWorldlinePath w x t)) := by
  let S := (Finset.univ : Finset (Fin w.2.1)).image (fun i=>(w.2.2 i).2)
  refine ⟨S,?_⟩
  intro t ht
  have he (i : Fin w.2.1) : (w.2.2 i).2 ≠ t := by
    intro hh
    apply ht
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hh⟩
  have hN (i : Fin w.2.1) : ∀ᶠ s in 𝓝 t, (w.2.2 i).2<s ↔ (w.2.2 i).2<t := by
    rcases lt_or_gt_of_ne (he i) with h|h
    · filter_upwards [Ioi_mem_nhds h] with s hs
      exact iff_of_true hs h
    · filter_upwards [Iio_mem_nhds h] with s hs
      exact iff_of_false (not_lt_of_ge hs.le) (not_lt_of_ge h.le)
  filter_upwards [eventually_all.mpr hN] with s hs
  have hC : orderedWorldlinePrefixCount w.2 x s=orderedWorldlinePrefixCount w.2 x t := by
    unfold orderedWorldlinePrefixCount
    apply Finset.sum_congr rfl
    intro i _
    simp only [hs i]
  simp [orderedPoissonWorldlinePath,hC]

def orderedWorldlineMeshAverage (M : ℕ) (f : ℝ→ℝ) : ℝ :=
    (∑ i : Fin (M+1), f (orderedWorldlineStepTime M i))/((M:ℝ)+1)

theorem orderedWorldlineMeshAverage_bound (M : ℕ) (f : ℝ→ℝ) (hf : ∀ t, |f t|≤1) :
    |orderedWorldlineMeshAverage M f|≤1 := by
  unfold orderedWorldlineMeshAverage
  have hp : 0<((M:ℝ)+1) := by positivity
  rw [abs_div,abs_of_pos hp]
  apply (div_le_one hp).mpr
  calc
    _ ≤ ∑ i : Fin (M+1),|f (orderedWorldlineStepTime M i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (M+1),(1:ℝ) := Finset.sum_le_sum fun i _=>hf _
    _ = _ := by simp [Nat.cast_add,Nat.cast_one]

private theorem orderedWorldlineSignedMeshEnergy_chart (M : ℕ) (s d : E→V) (collar : H→V)
    (K : ℝ) (ext : H→ℝ→Bool) (P : ℝ→V→Bool) :
    orderedWorldlineSignedMeshEnergy M s d collar K ext
      (fun z=>P (orderedWorldlineStepTime M z.2) z.1) =
    K * ((∑ e,orderedWorldlineMeshAverage M (fun t=>spin (P t (s e))*spin (P t (d e))))+
         (∑ h,orderedWorldlineMeshAverage M (fun t=>spin (P t (collar h))*spin (ext h t)))) := by
  unfold orderedWorldlineSignedMeshEnergy orderedWorldlineMeshAverage
  rw [mul_add]
  simp_rw [Finset.mul_sum,Finset.sum_div]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

private theorem orderedPoissonSignedMesh_energy_bound (M : ℕ) (s d : E→V) (collar : H→V)
    (K : ℝ) (ext : H→ℝ→Bool) (w : OrderedPoissonWorldlineSample V) :
    |orderedWorldlineSignedMeshEnergy M s d collar K ext
      (orderedWorldlineRead orderedPoissonWorldlinePath M w)| ≤
    |K| *((Fintype.card E:ℝ)+(Fintype.card H:ℝ)) := by
  have he := orderedWorldlineSignedMeshEnergy_chart M s d collar K ext
    (fun t x => orderedPoissonWorldlinePath w x t)
  rw [show orderedWorldlineRead orderedPoissonWorldlinePath M w =
    (fun z=>orderedPoissonWorldlinePath w z.1 (orderedWorldlineStepTime M z.2)) by rfl,he,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg K)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  all_goals
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _,(1:ℝ) := Finset.sum_le_sum fun _ _ => orderedWorldlineMeshAverage_bound _ _
        (fun _=>by simp [abs_mul,orderedWorldline_abs_spin])
      _ = _ := by simp

/-- The exact signed interaction, not just an absolute moment bound,
is the limit of its finite-mesh action. -/
theorem orderedPoissonSignedMesh_energy_tendsto (s d : E→V) (collar : H→V)
    (K : ℝ) (ext : H→ℝ→Bool) (hExt : ∀ h, OrderedFiniteJump (fun t=>spin (ext h t)))
    (w : OrderedPoissonWorldlineSample V) :
    Tendsto (fun M => orderedWorldlineSignedMeshEnergy M s d collar K ext
      (orderedWorldlineRead orderedPoissonWorldlinePath M w)) atTop
      (𝓝 (orderedWorldlineSignedEnergy s d collar K (orderedPoissonWorldlinePath w) ext)) := by
  have hi (e : E) := orderedWorldline_meshAverage_tendsto
    (fun t=>spin (orderedPoissonWorldlinePath w (s e) t)*spin (orderedPoissonWorldlinePath w (d e) t))
    1 (fun _=>by simp [abs_mul,orderedWorldline_abs_spin])
    (orderedFiniteJump_mul (orderedPoissonWorldline_spin_finiteJump w _) (orderedPoissonWorldline_spin_finiteJump w _))
  have hc (h : H) := orderedWorldline_meshAverage_tendsto
    (fun t=>spin (orderedPoissonWorldlinePath w (collar h) t)*spin (ext h t))
    1 (fun _=>by simp [abs_mul,orderedWorldline_abs_spin])
    (orderedFiniteJump_mul (orderedPoissonWorldline_spin_finiteJump w _) (hExt h))
  have h₀ := tendsto_finsetSum Finset.univ (fun (e : E) _=>hi e)
  have h₁ := tendsto_finsetSum Finset.univ (fun (h : H) _=>hc h)
  have h := (h₀.add h₁).const_mul K
  have he (M : ℕ) := orderedWorldlineSignedMeshEnergy_chart M s d collar K ext
    (fun t x => orderedPoissonWorldlinePath w x t)
  change Tendsto (fun M => orderedWorldlineSignedMeshEnergy M s d collar K ext
    (fun z=>orderedPoissonWorldlinePath w z.1 (orderedWorldlineStepTime M z.2))) atTop _
  simpa only [he,orderedWorldlineSignedEnergy,orderedWorldlineMeshAverage] using h

theorem orderedPoissonPhysicalSignedRiemann
    (ν : Measure (OrderedPoissonWorldlineSample V))
    (s d : E→V) (collar : H→V) (K : ℝ) (ext : H→ℝ→Bool)
    (hExt : ∀ h, OrderedFiniteJump (fun t=>spin (ext h t))) :
    Nonempty (OrderedWorldlineRawSignedRiemann ν orderedPoissonWorldlinePath s d collar K ext) := by
  have hm (M : ℕ) : Measurable (fun w => orderedWorldlineSignedMeshEnergy M s d collar K ext
      (orderedWorldlineRead orderedPoissonWorldlinePath M w)) :=
    (measurable_of_countable (orderedWorldlineSignedMeshEnergy M s d collar K ext)).comp
      (orderedPoissonWorldlineRead_measurable M)
  have hlim w := orderedPoissonSignedMesh_energy_tendsto s d collar K ext hExt w
  have hB (M : ℕ) (w : OrderedPoissonWorldlineSample V) :=
    orderedPoissonSignedMesh_energy_bound M s d collar K ext w
  have hlB w : |orderedWorldlineSignedEnergy s d collar K (orderedPoissonWorldlinePath w) ext| ≤
      |K| *((Fintype.card E:ℝ)+(Fintype.card H:ℝ)) :=
    (isClosed_Iic.preimage continuous_abs).mem_of_tendsto (hlim w)
      (Eventually.of_forall fun M=>hB M w)
  exact ⟨⟨_,hm,measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr hlim),
    fun M => ae_of_all _ (hB M),ae_of_all _ hlB,ae_of_all _ hlim⟩⟩

end TFIMCKG
