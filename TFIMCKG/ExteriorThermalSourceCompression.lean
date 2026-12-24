module
public import TFIMCKG.ExteriorCompressedGibbsSource
public import TFIMCKG.ExteriorThermalClockTune
public import TFIMCKG.SpinBallGrowth

/-! Lemma 5.4, first (source compression) estimate on physical 2D balls.
No joint LPPL theorem is silently assumed: its exact local test premise
is explicit. The complete nested suffix inequality is already in
TransportPhysicalHeat. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def exteriorNormalizedGibbsSource {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (X : Matrix n n ℂ) :
    EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n) :=
  let c := (((gibbsDensity Q hQ).matrix*X).trace.re:ℂ)
  let D := gibbsSourceScreen Q X-c • (1:Matrix n n ℂ)
  (-1/4:ℂ) • (exteriorMultiplier true D+exteriorMultiplier false D)

def exteriorThermalHeatRate (K g : ℝ) : ℝ :=
  50*max 0 (max (exteriorVarFinalConstant K g) (exteriorClockLocalExponent K g))+4

def exteriorThermalSourcePrefactor : ℝ :=
  1+2*Real.sqrt 2+(2*sechExpMoment Real.pi)^2*Real.sqrt 2

set_option maxHeartbeats 1500000 in
theorem exterior_tfim_thermal_source_compression
    (L : ℕ) (b : Boundary) (K g : ℝ) (i : Site L) (r : ℕ)
    (X : SpinCutMatrix (Site L)) (hXH : X.IsHermitian)
    (hX : X ∈ spinCutAlgebra (spinLightConeBall b i r : Set _)) (hXn : ‖X‖≤1)
    (f : ℝ) (hf : 0≤f) :
    let B := spinLightConeBall b i r
    let Q := hamiltonian L b K g
    let hQ := hamiltonian_isHermitian L b K g
    let p := exteriorTFIMRegionalProposal L B
    let E := exteriorRegisterReindex (spinRegisterSplit B)
    let hQ' := physicalEmbedding_hermitian E.toStarAlgHom hQ
    let t := Real.exp (exteriorThermalHeatRate K g*(1+(r:ℝ))^4)
    let P := exteriorDoubledHeatEuclidean hQ p t
    exteriorTiltTestEnvelope (E Q) hQ' (E X) f →
    ‖P.comp ((exteriorNormalizedGibbsSource hQ X).comp P)‖≤
      (f+exteriorThermalSourcePrefactor*Real.exp (-(r:ℝ)/2))/2 := by
  intro B Q hQ p E hQ' t P hTilt
  let T := max 0 (max (exteriorVarFinalConstant K g) (exteriorClockLocalExponent K g))
  let z := Real.exp (-(r:ℝ))
  let M := 1/(Real.exp 1*t)
  let C := Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card z)^2)
  let A := Real.exp (exteriorClockLocalExponent K g*(exteriorClockSize B.card z)^2)
  let D := Real.sqrt (2*z)+Real.sqrt (2*C)*Real.sqrt (Real.sqrt M)+
    (z+(2*sechExpMoment Real.pi)^2*Real.sqrt (2*(A*Real.sqrt M)))
  have ht : 0<t := Real.exp_pos _
  have hz : 0<z := Real.exp_pos _
  have hz₁ : z≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hC : exteriorVarFinalConstant K g≤T := (le_max_left _ _).trans (le_max_right _ _)
  have hA : exteriorClockLocalExponent K g≤T := (le_max_right _ _).trans (le_max_right _ _)
  have hT : 0≤T := le_max_left _ _
  have hN : (B.card:ℝ)≤4*(1+(r:ℝ))^2 := by
    have h := card_spinLightConeBall_le_square b i r
    have hh : (B.card:ℝ)≤(2*(r:ℝ)+1)^2 := by
      exact_mod_cast h
    exact hh.trans (by nlinarith only [Nat.cast_nonneg (α:=ℝ) r,sq_nonneg (r:ℝ)])
  have hclock : exteriorClockSize B.card z=1+(B.card:ℝ)+(r:ℝ) := by
    unfold exteriorClockSize z
    rw [one_div,←Real.exp_neg,neg_neg,Real.log_exp]
  have hD : D≤exteriorThermalSourcePrefactor*Real.exp (-(r:ℝ)/2) := by
    unfold D C A
    rw [hclock]
    exact exterior_screen_clock_scalar_envelope (Nat.cast_nonneg _) (Nat.cast_nonneg _) hN hC hA hT
  let c := (gibbsDensity Q hQ).matrix
  let U (left : Bool) := exteriorMultiplier left (gibbsSourceScreen Q X-(((c*X).trace.re:ℝ):ℂ) • 1)
  let F (left : Bool) := P.comp ((U left).comp P)
  have hF (left : Bool) : ‖F left‖≤f+D := by
    have h := exterior_tfim_compressed_screen_bound L B b K g X hXH hX hXn f z z t hf hz hz₁ hz hz₁ ht left hTilt
    change ‖F left‖ ≤ f+Real.sqrt (2*z)+Real.sqrt (2*C)*Real.sqrt (Real.sqrt M)+
      (z+(2*sechExpMoment Real.pi)^2*Real.sqrt (2*(A*Real.sqrt M))) at h
    unfold D
    linarith only [h]
  have he : P.comp ((exteriorNormalizedGibbsSource hQ X).comp P) =
      (-1/4:ℂ) • (F true+F false) := by
    ext1 v
    change P (((-1/4:ℂ) • (U true+U false)) (P v)) =
      (-1/4:ℂ) • ((F true) v+(F false) v)
    simp [F,ContinuousLinearMap.comp_apply,map_smul,map_add]
  rw [he,norm_smul]
  have hs : ‖(-1/4:ℂ)‖=1/4 := by norm_num
  rw [hs]
  have h := (norm_add_le (F true) (F false)).trans (add_le_add (hF true) (hF false))
  have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤1/4 by norm_num)
  linarith only [h',hD]

end TFIMCKG
