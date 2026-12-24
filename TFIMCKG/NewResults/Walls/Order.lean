module

public import TFIMCKG.DisorderedIsingMonotone
import TFIMCKG.NewResults.Queries.Corners
import TFIMCKG.NewResults.Slab.DSSPins

/-!
# Extremal face fields for finite Ising partitions

Appendix K.4.1, p. 150, L5648–5654. Ordered field increments have
nonnegative mixed differences even with a signed background. Subtracting
the lower faces then bounds the cross difference for two arbitrary pairs
of fields by the difference at the extremal faces.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- Log partition of a finite Ising graph in the signed field `h`. -/
def fieldLogZ (src dst : E → V) (J : E → ℝ) (h : V → ℝ) : ℝ :=
  Real.log (∑ σ, disorderedIsingWeight src dst J h σ)

/-- The mixed difference for ordered increments is a nonnegative sum of
spin covariances at a common interpolated field. -/
theorem fieldLogZ_mixed_nonneg (src dst : E → V) (J : E → ℝ) (b : V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) {u u' v v' : V → ℝ} (hu : u ≤ u') (hv : v ≤ v') :
    0 ≤ fieldLogZ src dst J (b + u' + v') - fieldLogZ src dst J (b + u + v') -
      (fieldLogZ src dst J (b + u' + v) - fieldLogZ src dst J (b + u + v)) := by
  let w := disorderedIsingWeight src dst J (b + u + v)
  let A := fun σ : SpinConfig V => ∑ i, (u' - u) i * spin (σ i)
  let B := fun σ : SpinConfig V => ∑ i, (v' - v) i * spin (σ i)
  let h := fun s t : ℝ => b + u + v + s • (u' - u) + t • (v' - v)
  have htilt (s t : ℝ) : tiltedWeight w A B s t = disorderedIsingWeight src dst J (h s t) := by
    funext σ
    simp only [w, A, B, h, tiltedWeight, disorderedIsingWeight, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Real.exp_add]
  have hpart (s t : ℝ) : Real.log (tiltedPartition w A B s t) = fieldLogZ src dst J (h s t) := by
    rw [tiltedPartition_eq_sum, htilt]
    rfl
  have hw (σ) : 0 < w σ := disorderedIsingWeight_pos src dst J _ σ
  obtain ⟨s, _, t, _, heq⟩ := log_tiltedPartition_four_corners_eq_cov A B
    (fun σ => (hw σ).le) ⟨fun _ => false, hw _⟩
  have hlaw : tiltedLaw w A B s t =
      disorderedSpinNormalized (disorderedIsingWeight src dst J (h s t)) := by
    funext σ
    rw [tiltedLaw_apply, tiltedPartition_eq_sum, htilt]
    rfl
  simp only [hpart, h, zero_smul, one_smul, add_zero] at heq
  rw [show b + u + v + (u' - u) = b + u' + v by abel,
    show b + u' + v + (v' - v) = b + u' + v' by abel,
    show b + u + v + (v' - v) = b + u + v' by abel] at heq
  rw [heq, hlaw, disorderedLawCov_comm,
    disorderedLawCov_linear _ _ (fun i (σ : SpinConfig V) => spin (σ i)) (u' - u)]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hu i)) ?_
  rw [disorderedLawCov_comm,
    disorderedLawCov_linear _ _ (fun j (σ : SpinConfig V) => spin (σ j)) (v' - v)]
  refine Finset.sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (hv j)) ?_
  let : Nonempty V := ⟨i⟩
  exact disorderedIsingSpinCov_nonneg src dst J (h s t) hJ i j

/- Subtracting the lower faces preserves the cross difference. For the
resulting function G, the gap G(a₁,y) − G(u,y) is increasing in y. -/
private theorem abs_cross_le_of_mixed_nonneg {X Y : Type*} [Preorder X] [Preorder Y]
    (F : X → Y → ℝ) {a₀ a₁ : X} {d₀ d₁ : Y} (ha : a₀ ≤ a₁) (hd : d₀ ≤ d₁)
    (hmix : ∀ {x x' y y'}, x ∈ Set.Icc a₀ a₁ → x' ∈ Set.Icc a₀ a₁ →
      y ∈ Set.Icc d₀ d₁ → y' ∈ Set.Icc d₀ d₁ → x ≤ x' → y ≤ y' →
      0 ≤ F x' y' - F x y' - (F x' y - F x y))
    {u u' : X} {v v' : Y} (hu : u ∈ Set.Icc a₀ a₁) (hu' : u' ∈ Set.Icc a₀ a₁)
    (hv : v ∈ Set.Icc d₀ d₁) (hv' : v' ∈ Set.Icc d₀ d₁) :
    |F u v + F u' v' - F u v' - F u' v| ≤ F a₁ d₁ + F a₀ d₀ - F a₁ d₀ - F a₀ d₁ := by
  let G x y := F x y - F x d₀ - F a₀ y + F a₀ d₀
  have ha₀ := Set.left_mem_Icc.mpr ha
  have ha₁ := Set.right_mem_Icc.mpr ha
  have hd₀ := Set.left_mem_Icc.mpr hd
  have hd₁ := Set.right_mem_Icc.mpr hd
  have upper {y z : Y} (hy : y ∈ Set.Icc d₀ d₁) (hz : z ∈ Set.Icc d₀ d₁) :
      F u y + F u' z - F u z - F u' y ≤ F a₁ d₁ + F a₀ d₀ - F a₁ d₀ - F a₀ d₁ := by
    have hzero : 0 ≤ G u' y := by
      unfold G
      linarith only [hmix ha₀ hu' hd₀ hy hu'.1 hy.1]
    have hright : G u y ≤ G u d₁ := by
      unfold G
      linarith only [hmix ha₀ hu hy hd₁ hu.1 hy.2]
    have hleft : G u' z ≤ G a₁ z := by
      unfold G
      linarith only [hmix hu' ha₁ hd₀ hz hu'.2 hz.1]
    have hgap : G a₁ z - G u z ≤ G a₁ d₁ - G u d₁ := by
      unfold G
      linarith only [hmix hu ha₁ hz hd₁ hu.2 hz.2]
    calc
      _ = G u y + G u' z - G u z - G u' y := by unfold G; ring
      _ ≤ G u d₁ + G a₁ z - G u z := by linarith only [hzero, hright, hleft]
      _ ≤ G a₁ d₁ := by linarith only [hgap]
      _ = _ := by unfold G; ring
  exact abs_le.mpr ⟨by linarith only [upper hv' hv], upper hv hv'⟩

/-- First part of (K.11). The two fields on each face may be incomparable,
and the background `b` may have either sign at every vertex. -/
theorem fieldLogZ_cross_le_extremes (src dst : E → V) (J : E → ℝ) (b a d : V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (ha : 0 ≤ a) (hd : 0 ≤ d) {u u' v v' : V → ℝ}
    (hu : u ∈ Set.Icc (-a) a) (hu' : u' ∈ Set.Icc (-a) a)
    (hv : v ∈ Set.Icc (-d) d) (hv' : v' ∈ Set.Icc (-d) d) :
    let F := fun x y => fieldLogZ src dst J (b + x + y)
    |F u v + F u' v' - F u v' - F u' v| ≤
      F a d + F (-a) (-d) - F a (-d) - F (-a) d := by
  intro F
  refine abs_cross_le_of_mixed_nonneg F (neg_le_self ha) (neg_le_self hd) ?_ hu hu' hv hv'
  intro x x' y y' _ _ _ _ hx hy
  exact fieldLogZ_mixed_nonneg src dst J b hJ hx hy

end TFIMCKG
