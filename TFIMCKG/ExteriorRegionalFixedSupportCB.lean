module
public import TFIMCKG.ExteriorRegionalAmplifierBounds
public import TFIMCKG.RegionalCutDimensions

/-! Scalar to completely bounded norm for §5.7, on the actual input
support. It is the dimension of H_Y, not H_Λ, that is squared. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
variable {L : ℕ} {a : Type*} [Fintype a] [DecidableEq a] [Nonempty a]

def exteriorRegionalCenterOnSupport (Y : Finset (Site L))
    (σ : SpinCutMatrix (Site L)) : SpinCutMatrix Y→L[ℂ]SpinCutMatrix (Site L) :=
  let E := spinInteriorStarEmbedding Y
  let tr := (Matrix.traceLinearMap (SpinConfig (Site L)) ℂ ℂ).comp (LinearMap.mulRight ℂ σ)
  (tr.comp E.toAlgHom.toLinearMap).toContinuousLinearMap.smulRight 1

def exteriorRegionalCenteredOnSupport (Y : Finset (Site L)) (σ : SpinCutMatrix (Site L))
    (T : SpinCutMatrix (Site L)→L[ℂ]SpinCutMatrix (Site L)) :
    SpinCutMatrix Y→L[ℂ]SpinCutMatrix (Site L) :=
  T.comp (spinInteriorStarEmbedding Y).toAlgHom.toLinearMap.toContinuousLinearMap-
    exteriorRegionalCenterOnSupport Y σ

theorem exterior_regional_centered_on_support_apply
    (Y : Finset (Site L)) (σ : SpinCutMatrix (Site L))
    (T : SpinCutMatrix (Site L)→L[ℂ]SpinCutMatrix (Site L)) (X : SpinCutMatrix Y) :
    let E := spinInteriorStarEmbedding Y
    exteriorRegionalCenteredOnSupport Y σ T X=T (E X)-((E X*σ).trace) • 1 := rfl

theorem exterior_regional_fixed_support_card {b : Boundary} {x : Site L} {r : ℕ}
    (Y : Finset (Site L)) (hY : Y⊆spinLightConeBall b x r) :
    (Fintype.card (SpinConfig Y):ℝ)^2≤((2:ℝ)^((2*r+1)^2))^2 := by
  have h : Y.card≤(2*r+1)^2 := (Finset.card_le_card hY).trans (card_spinLightConeBall_le_square b x r)
  simp only [SpinConfig,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat]
  gcongr <;> norm_num

/-- Actual CKG channel on the full register after idle amplification.
The block involving the centered scalar is the trace expectation only
on the physical support, with the actual full Gibbs reference. -/
theorem exterior_regional_fixed_support_physical_blocks
    (Y : Finset (Site L)) (σ : SpinCutMatrix (Site L))
    {Q : SpinCutMatrix (Site L)} (hQ : Q.IsHermitian)
    {j : Type*} [Fintype j] (p : j→SpinCutMatrix (Site L)) (hp : ∀j,(p j).IsHermitian)
    (t : ℝ) (X : Matrix (a×SpinConfig Y) (a×SpinConfig Y) ℂ) :
    let J := exteriorFirstIdleEmbedding (a:=a) (n:=SpinConfig (Site L))
    let T := NormedSpace.exp (t • (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap)
    let T' := NormedSpace.exp (t • (gaussianHeisenbergLinearMap
      (physicalEmbedding_hermitian J hQ) (fun i=>J (p i))).toContinuousLinearMap)
    let E := (spinInteriorStarEmbedding Y).toAlgHom.toLinearMap.toContinuousLinearMap
    let X' := exteriorRegionalRectAmplify E X
    let C : Matrix a a ℂ := fun i k=>((E (exteriorHeatBlock X i k))*σ).trace
    exteriorRegionalRectAmplify (exteriorRegionalCenteredOnSupport Y σ T) X =
      T' X'- C ⊗ₖ (1:SpinCutMatrix (Site L)) := by
  intro J T T' E X' C
  have hT : T'=exteriorHeatAmplified (a:=a) T :=
    exterior_gaussian_observable_semigroup_amplified hQ p hp t
  rw [hT]
  ext ⟨i,u⟩ ⟨k,v⟩
  change (exteriorRegionalCenteredOnSupport Y σ T (exteriorHeatBlock X i k)) u v =
    T (exteriorHeatBlock X' i k) u v-(C i k)*((1:SpinCutMatrix (Site L)) u v)
  have he : exteriorHeatBlock X' i k=E (exteriorHeatBlock X i k) := rfl
  rw [exterior_regional_centered_on_support_apply,he]
  rfl

theorem exterior_regional_fixed_support_cb_of_scalar {b : Boundary} {x : Site L} {r : ℕ}
    (Y : Finset (Site L)) (hY : Y⊆spinLightConeBall b x r)
    (σ : SpinCutMatrix (Site L)) (T : SpinCutMatrix (Site L)→L[ℂ]SpinCutMatrix (Site L))
    (ε : ℝ) (hε : 0≤ε)
    (h : ∀ X : SpinCutMatrix Y,
      ‖T (spinInteriorStarEmbedding Y X)-((spinInteriorStarEmbedding Y X*σ).trace) •
        (1:SpinCutMatrix (Site L))‖≤ε*‖X‖) :
    ‖exteriorRegionalRectAmplify (a:=a) (exteriorRegionalCenteredOnSupport Y σ T)‖≤
      ((2:ℝ)^((2*r+1)^2))^2*ε := by
  have hh : ‖exteriorRegionalCenteredOnSupport Y σ T‖≤ε :=
    ContinuousLinearMap.opNorm_le_bound _ hε (fun X=>by rw [exterior_regional_centered_on_support_apply];exact h X)
  exact (exterior_regional_rect_amplification_le _).trans <|
    mul_le_mul (exterior_regional_fixed_support_card Y hY) hh (norm_nonneg _) (by positivity)

end TFIMCKG
