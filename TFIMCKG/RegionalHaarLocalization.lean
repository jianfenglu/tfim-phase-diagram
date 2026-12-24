module

public import TFIMCKG.RegionalKrausLocalization
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-! Haar twirling on an exterior matrix factor for the regional Gaussian
Kraus column, with an exact interior-tensor-identity target. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator CStarAlgebra ComplexOrder MatrixOrder Kronecker

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

private def haarProbRight : Measure G :=
  (Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts G)).inv

private instance : IsProbabilityMeasure (haarProbRight (G := G)) where
  measure_univ := by
    rw [haarProbRight, Measure.inv_apply, inv_univ]
    exact Measure.haarMeasure_self

private instance : (haarProbRight (G := G)).IsMulRightInvariant := by
  unfold haarProbRight
  infer_instance

private def haarAction (U : G →* ↥(unitary (Matrix n n ℂ))) (A : Matrix n n ℂ) (g : G) :=
  (U g : Matrix n n ℂ)ᴴ * A * (U g : Matrix n n ℂ)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem haarAction_cont (U : G →* ↥(unitary (Matrix n n ℂ))) (hU : Continuous U)
    (A : Matrix n n ℂ) : Continuous (haarAction U A) := by
  have hx : Continuous fun g => (U g : Matrix n n ℂ) := continuous_subtype_val.comp hU
  unfold haarAction
  fun_prop

private def haarTwirl (U : G →* ↥(unitary (Matrix n n ℂ))) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ g : G, haarAction U A g ∂haarProbRight

private theorem haarTwirl_commute (U : G →* ↥(unitary (Matrix n n ℂ))) (hU : Continuous U)
    (A : Matrix n n ℂ) (h : G) : Commute (haarTwirl U A) (U h : Matrix n n ℂ) := by
  let u : Matrix n n ℂ := U h
  let μ : Measure G := haarProbRight
  let P := (LinearMap.mulLeftRight ℂ (uᴴ,u)).toContinuousLinearMap
  have hc := haarAction_cont U hU A
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hcomp (g : G) : P (haarAction U A g) = haarAction U A (g*h) := by
    simp [P, haarAction, u, map_mul, Matrix.conjTranspose_mul, mul_assoc]
  have he : P (haarTwirl U A) = haarTwirl U A := by
    exact (P.integral_comp_comm hi).symm.trans <| calc
      _ = (∫ g : G, haarAction U A (g*h) ∂μ) := by simp_rw [hcomp]
      _ = _ := integral_mul_right_eq_self (μ := haarProbRight) _ _
  change uᴴ * haarTwirl U A * u = haarTwirl U A at he
  change haarTwirl U A * u = u * haarTwirl U A
  have hu : u*uᴴ=1 := Unitary.coe_mul_star_self (U h)
  simpa only [← mul_assoc, hu, one_mul] using congrArg (fun M => u*M) he

private theorem haarColumn_bound (Γ : ι → Matrix n n ℂ) (h : (∑ a, (Γ a)ᴴ * Γ a) = 1)
    (U : G →* ↥(unitary (Matrix n n ℂ))) (hU : Continuous U) (ε : ℝ)
    (he : ∀ g, ‖(U g : Matrix n n ℂ) - entropyKrausChannel Γ (U g)‖ ≤ ε) :
    ‖regionalKrausColumn (fun a => Γ a - haarTwirl U (Γ a))‖ ≤ Real.sqrt (2*ε) := by
  let μ : Measure G := haarProbRight
  let X (g : G) := regionalKrausColumn (fun a => Γ a - haarAction U (Γ a) g)
  have hc : Continuous X := by
    apply continuous_matrix
    intro i j
    change Continuous fun g => Γ i.1 i.2 j - haarAction U (Γ i.1) g i.2 j
    exact continuous_const.sub ((haarAction_cont U hU _).matrix_elem _ _)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have eq : regionalKrausColumn (fun a => Γ a - haarTwirl U (Γ a)) = ∫ g : G, X g ∂μ := by
    ext ⟨a,i⟩ j
    let ev := (Matrix.entryLinearMap ℂ ℂ (a,i) j).toContinuousLinearMap
    let e := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
    have hi' := (haarAction_cont U hU (Γ a)).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
    have hid : ∫ g, Γ a - haarAction U (Γ a) g ∂μ = Γ a - haarTwirl U (Γ a) := by
      rw [integral_sub (integrable_const _) hi', integral_const]
      simp [μ, haarTwirl]
    have hid' : (∫ g, e (Γ a - haarAction U (Γ a) g) ∂μ) = e (Γ a - haarTwirl U (Γ a)) :=
      (e.integral_comp_comm ((integrable_const _).sub hi')).trans (congrArg e hid)
    exact hid'.symm.trans (ev.integral_comp_comm hi)
  rw [eq]
  have bound : ∀ᵐ g ∂μ, ‖X g‖ ≤ Real.sqrt (2*ε) := ae_of_all μ fun g =>
    Real.le_sqrt_of_sq_le ((regionalKrausColumn_conjugation_bound Γ h (U g)).trans
      (mul_le_mul_of_nonneg_left (he g) (by norm_num)))
  simpa [μ] using norm_integral_le_of_norm_le_const bound


section Bipartite

variable {i o : Type*} [Fintype i] [DecidableEq i] [Fintype o] [DecidableEq o] [Nonempty o]

/-- The full exterior unitary group, acting as identity on the interior. -/
def gaussianExteriorUnitaryRep :
    ↥(unitary (Matrix o o ℂ)) →* ↥(unitary (Matrix (i × o) (i × o) ℂ)) where
  toFun u := ⟨(1 : Matrix i i ℂ) ⊗ₖ (u : Matrix o o ℂ),
    Matrix.kronecker_mem_unitary (one_mem (unitary _)) u.2⟩
  map_one' := Subtype.ext Matrix.one_kronecker_one
  map_mul' _ _ := Subtype.ext (by
    change (1 : Matrix i i ℂ) ⊗ₖ (_ * _) = (_ ⊗ₖ _) * (_ ⊗ₖ _)
    rw [← Matrix.mul_kronecker_mul, one_mul])

omit [Nonempty o] in
private theorem exteriorRep_cont :
    Continuous (gaussianExteriorUnitaryRep (i := i) (o := o)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro a b
  change Continuous fun u : ↥(unitary (Matrix o o ℂ)) =>
    (1 : Matrix i i ℂ) a.1 b.1 * (u : Matrix o o ℂ) a.2 b.2
  exact continuous_const.mul (continuous_subtype_val.matrix_elem _ _)

private theorem exteriorGroup_compact : CompactSpace ↥(unitary (Matrix o o ℂ)) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Matrix o o ℂ) 1).of_isClosed_subset isClosed_unitary
  intro x hx
  simpa [Metric.mem_closedBall, dist_zero_right] using (CStarRing.norm_coe_unitary (⟨x,hx⟩ : unitary (Matrix o o ℂ))).le

omit [Nonempty o] in
/-- The commutant of the exterior unitary group is exactly the matrices
of the form interior matrix tensor exterior identity. -/
theorem regional_eq_tensor_one_of_commute_exterior (A : Matrix (i × o) (i × o) ℂ)
    (hc : ∀ u : ↥(unitary (Matrix o o ℂ)), Commute A ((1 : Matrix i i ℂ) ⊗ₖ (u : Matrix o o ℂ))) :
    ∃ B : Matrix i i ℂ, A = B ⊗ₖ (1 : Matrix o o ℂ) := by
  let W (a b : i) := Matrix.of fun x y : o => A (a,x) (b,y)
  have hb (a b : i) (u : ↥(unitary (Matrix o o ℂ))) : Commute (W a b) (u : Matrix o o ℂ) := by
    apply Matrix.ext
    intro x y
    have he := congrArg (fun M : Matrix (i × o) (i × o) ℂ => M (a,x) (b,y)) (hc u).eq
    simpa [W, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_irrel] using he
  have hs (a b : i) : ∃ c : ℂ, Matrix.scalar o c = W a b := by
    apply Matrix.mem_range_scalar_iff_commute_single'.mpr
    intro x y
    obtain ⟨u,c,he,_⟩ := CStarAlgebra.exists_sum_four_unitary (Matrix.single x y (1 : ℂ))
    rw [he]
    apply Commute.sum_left
    intro k _
    exact (hb a b (u k)).symm.smul_left (c k)
  choose B hB using hs
  refine ⟨Matrix.of B, ?_⟩
  ext ⟨a,x⟩ ⟨b,y⟩
  have hh := congrArg (fun M : Matrix o o ℂ => M x y) (hB a b)
  by_cases h : x=y <;> simpa [W, Matrix.scalar_apply, Matrix.diagonal, Matrix.one_apply, h] using hh.symm

/-- Literal exterior-Haar statement used in Lemma 7.2. For any normalized
Kraus list whose channel fixes exterior unitaries to ε in operator norm,
there are exact interior-only Kraus approximants with collective, dimension-
and Kraus-count-independent error at most √(2ε). No covariance of the
individual Kraus matrices is assumed. -/
theorem regionalKraus_exists_interior_column
    (Γ : ι → Matrix (i × o) (i × o) ℂ) (hu : (∑ a, (Γ a)ᴴ * Γ a) = 1)
    (ε : ℝ) (he : ∀ u : ↥(unitary (Matrix o o ℂ)),
      let v := (1 : Matrix i i ℂ) ⊗ₖ (u : Matrix o o ℂ)
      ‖v - entropyKrausChannel Γ v‖ ≤ ε) :
    ∃ B : ι → Matrix i i ℂ, ‖regionalKrausColumn
      (fun a => Γ a - B a ⊗ₖ (1 : Matrix o o ℂ))‖ ≤ Real.sqrt (2*ε) := by
  let H := ↥(unitary (Matrix o o ℂ))
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : CompactSpace H := exteriorGroup_compact
  let U := gaussianExteriorUnitaryRep (i := i) (o := o)
  let hU : Continuous U := exteriorRep_cont
  have hk (a : ι) := regional_eq_tensor_one_of_commute_exterior
    (haarTwirl U (Γ a)) (fun u => haarTwirl_commute U hU (Γ a) u)
  choose B hB using hk
  refine ⟨B, ?_⟩
  simp_rw [← hB]
  exact haarColumn_bound Γ hu U hU ε he

/-- Applied to the literal physical Gaussian CKG map, exterior fixing
controls *both* the canonical list and its modular dual. The approximants
on each side of the Gibbs-dressed decomposition are strictly interior. -/
theorem gaussianRegionalSemigroup_exists_interior_dual_columns [Nonempty i]
    {Q : Matrix (i × o) (i × o) ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix (i × o) (i × o) ℂ) (hp : ∀ a, (p a).IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) (ε : ℝ)
    (he : ∀ u : ↥(unitary (Matrix o o ℂ)),
      let v := (1 : Matrix i i ℂ) ⊗ₖ (u : Matrix o o ℂ)
      ‖v - gaussianRegionalSemigroupCP hQ p hp t ht v‖ ≤ ε) :
    let Φ := gaussianRegionalSemigroupCP hQ p hp t ht
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    let Ω := (gibbsSqrt_posDef Q hQ).isUnit.unit
    ∃ B D : (i × o) × (i × o) → Matrix i i ℂ,
      ‖regionalKrausColumn (fun a => Γ a - B a ⊗ₖ (1 : Matrix o o ℂ))‖ ≤ Real.sqrt (2*ε) ∧
      ‖regionalKrausColumn (fun a => entropyKrausDual Ω (Γ a) - D a ⊗ₖ (1 : Matrix o o ℂ))‖ ≤
        Real.sqrt (2*ε) := by
  let Φ := gaussianRegionalSemigroupCP hQ p hp t ht
  let Γ := entropyCanonicalKraus Φ.toLinearMap
  let Ω := (gibbsSqrt_posDef Q hQ).isUnit.unit
  have hΩ : (Ω : Matrix (i × o) (i × o) ℂ) = gibbsSqrt Q hQ := IsUnit.unit_spec _
  have hH : ((Ω : Matrix (i × o) (i × o) ℂ)).IsHermitian := hΩ ▸ (gibbsSqrt_posDef Q hQ).isHermitian
  have hΓ := entropyCanonicalKraus_of_unital_cp Φ (gaussianRegionalSemigroupCP_unital hQ p hp t ht)
  have hr (A) : Φ A = entropyKrausChannel Γ A := hΓ.1 A
  have hk (X Y : Matrix (i × o) (i × o) ℂ) : entropyKrausKMS Ω X (entropyKrausChannel Γ Y) =
      entropyKrausKMS Ω (entropyKrausChannel Γ X) Y := by
    rw [← hr, ← hr, hΩ]
    exact gaussianRegionalSemigroupCP_kms hQ p hp t ht X Y
  have hd (X) := entropyKrausChannel_eq_dual_of_kms_symmetric Ω hH Γ hk X
  have hu := entropyKrausDual_complete_of_kms_symmetric Ω hH Γ hk hΓ.2
  obtain ⟨B,hB⟩ := regionalKraus_exists_interior_column Γ hΓ.2 ε (fun u => by
    dsimp only; rw [← hr]; exact he u)
  obtain ⟨D,hD⟩ := regionalKraus_exists_interior_column _ hu ε (fun u => by
    dsimp only; rw [← hd, ← hr]; exact he u)
  exact ⟨B,D,hB,hD⟩

end Bipartite

end TFIMCKG
