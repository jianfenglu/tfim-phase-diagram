module

public import TFIMCKG.Unconditional.Unique.Stable
public import TFIMCKG.OrderedLocalPhysicalGridApproximants
public import TFIMCKG.OrderedCylinderLimitCovariance

/-!
# Finite dyadic atom probabilities

Compare expectations through the finitely many possible words read by
the estimator. Only the probabilities of the words require limits.
The coefficients may vary with the fine mesh.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Unique
open MeasureTheory Filter
open scoped Classical Topology
attribute [local instance] orderedFKCenteredTag_measurableSpace

variable {I : Type} {R : ℕ}

def atomEvent (q : I → OrderedFKDyadicIndex OrderedFKAmbientTag) (a : I → Bool) :
    Set OrderedFKAmbientDyadicCode := {C | C ∘ q = a}

variable [Fintype I]

theorem atomEvent_measurable (q : I → OrderedFKDyadicIndex OrderedFKAmbientTag) (a : I → Bool) :
    MeasurableSet (atomEvent q a) := by
  have hm : Measurable (fun C : OrderedFKAmbientDyadicCode => C ∘ q) :=
    Measurable.of_eval fun i => measurable_pi_apply (q i)
  exact hm (measurableSet_singleton a)

theorem atomEvent_tendsto (q : I → OrderedFKDyadicIndex OrderedFKAmbientTag) (a : I → Bool)
    {μ : ℕ → Measure OrderedFKAmbientDyadicCode} {ν : Measure OrderedFKAmbientDyadicCode}
    (h : OrderedMultitimeCylinderConvergence μ ν) :
    Tendsto (fun R => (μ R).real (atomEvent q a)) atTop (𝓝 (ν.real (atomEvent q a))) := by
  have hf : OrderedFiniteRationalObservable
      ((atomEvent q a).indicator (1 : OrderedFKAmbientDyadicCode → ℝ)) := by
    refine (show (atomEvent q a).indicator (1 : OrderedFKAmbientDyadicCode → ℝ) =
        fun C => ({a} : Set (I → Bool)).indicator (1 : (I → Bool) → ℝ) (C ∘ q) from ?_) ▸ ?_
    · funext C
      by_cases hq : C ∘ q = a <;> simp [atomEvent, Set.indicator, hq]
    · exact orderedFiniteRationalObservable_of_queries q _
  simpa only [integral_indicator_one (atomEvent_measurable q a)] using
    orderedMultitimeCylinder_finiteObservable_tendsto μ ν h _ hf

abbrev LocalIndex (R : ℕ) :=
  OrderedFKDyadicIndex (OrderedRectBond (2*R) (2*R) ⊕ Site (2*R+1))

variable {T : ℕ → Type} [∀ M, Fintype (T M)]

def meshAtom (R : ℕ) (K g : ℝ) (π : ∀ M, Nodes R M → T M)
    (z : I → LocalIndex R) (a : I → Bool) (M : ℕ) : ℝ :=
  fkFreeAverage (π M ∘ graphFKSrc orderedRectBondSrc)
    (π M ∘ graphFKDst orderedRectBondDst) (graphFKCoupling M (fun _ => K) g)
    (fun ω => @ite ℝ ((fun i => orderedFKMeshDyadicCode M ω (z i)) = a)
      (Classical.propDecidable _) 1 0)

theorem MeshLimit.atom {K g : ℝ} {hK : 0 ≤ K} {hg : 0 < g}
    {ν : Measure OrderedFKAmbientDyadicCode} {π : ∀ M, Nodes R M → T M}
    (h : MeshLimit R K g hK hg ν π) (z : I → LocalIndex R)
    (q : I → OrderedFKDyadicIndex OrderedFKAmbientTag)
    (hq : ∀ i, (orderedFKCenteredTag R (z i).1,(z i).2) = q i) (a : I → Bool) :
    Tendsto (meshAtom R K g π z a) atTop (𝓝 (ν.real (atomEvent q a))) := by
  let _ := orderedFKCenteredTag_measurableSingleton R
  refine h _ (fun M ω => (fun i => orderedFKMeshDyadicCode M ω (z i)) = a)
    (atomEvent_measurable q a) ?_
  filter_upwards [base_full R K g hK hg] with w hw
  filter_upwards [orderedFKMeshDyadicCode_eventually w hw (Finset.univ.image z)] with M hM
  have he : (fun i => orderedFKMeshDyadicCode M (graphPoissonSampleOpen w.2 M) (z i)) =
      orderedFKAmbientDyadicReadout R w ∘ q := by
    funext i
    rw [Function.comp_apply, ← hq i, hM (z i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    exact (orderedFKAmbientDyadicReadout_registered R w
      (orderedFKCenteredTag R (z i).1,(z i).2) (z i).1 rfl).symm
  exact Iff.of_eq (congrArg (· = a) he)

theorem read_by_atoms (K g : ℝ) (π : ∀ M, Nodes R M → T M)
    (z : I → LocalIndex R) (M : ℕ) (F : (I → Bool) → ℝ) :
    fkFreeAverage (π M ∘ graphFKSrc orderedRectBondSrc)
      (π M ∘ graphFKDst orderedRectBondDst) (graphFKCoupling M (fun _ => K) g)
      (fun ω => F (fun i => orderedFKMeshDyadicCode M ω (z i))) =
    ∑ a, F a * meshAtom R K g π z a M := by
  unfold meshAtom fkFreeAverage
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm (s := Finset.univ (α := I → Bool))]
  apply congrArg (· / _)
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single_of_mem (fun i => orderedFKMeshDyadicCode M ω (z i))
    (Finset.mem_univ _)]
  · simp [mul_comm]
  · intro a _ ha
    simp [Ne.symm ha]


private theorem difference {X Y C δ : ℝ} (u v F : I → ℝ)
    (hu : |X - ∑ i, F i * u i| ≤ δ) (hv : |Y - ∑ i, F i * v i| ≤ δ)
    (hF : ∀ i, |F i| ≤ C) :
    |X-Y| ≤ 2*δ + C * ∑ i, |u i - v i| := by
  have h : |(∑ i, F i * u i) - ∑ i, F i * v i| ≤ C * ∑ i, |u i - v i| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hF i) (abs_nonneg _)
  rw [abs_le] at hu hv h ⊢
  constructor <;> linarith only [hu, hv, h]

theorem limit_difference {x y C δ : ℝ} {X Y : ℕ → ℝ} {u v : I → ℕ → ℝ}
    {a b : I → ℝ} (n : ℕ)
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y))
    (hu : ∀ i, Tendsto (u i) atTop (𝓝 (a i))) (hv : ∀ i, Tendsto (v i) atTop (𝓝 (b i)))
    (h : ∀ M w : ℕ, M+1 = 2^n*w → ∃ F : I → ℝ,
      |X M - ∑ i, F i * u i M| ≤ δ ∧ |Y M - ∑ i, F i * v i M| ≤ δ ∧
      ∀ i, |F i| ≤ C) :
    |x-y| ≤ 2*δ + C * ∑ i, |a i - b i| := by
  let L (m : ℕ) := 2^n*(m+1)-1
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro m
    have hm : m+1 ≤ 2^n*(m+1) := Nat.le_mul_of_pos_left _ (by positivity)
    change m ≤ 2^n*(m+1)-1
    omega
  have hab := tendsto_finsetSum Finset.univ fun i _ => ((hu i).sub (hv i)).abs
  refine le_of_tendsto_of_tendsto' (((hX.sub hY).abs).comp hL)
    (((hab.const_mul C).const_add (2*δ)).comp hL) ?_
  intro m
  have he : L m + 1 = 2^n*(m+1) :=
    Nat.sub_add_cancel (Nat.succ_le_iff.mpr (by positivity))
  obtain ⟨F, hf, hg, hF⟩ := h (L m) (m+1) he
  exact difference (fun i => u i (L m)) (fun i => v i (L m)) F hf hg hF

end TFIMCKG.Unique
