module
public import TFIMCKG.RegionalPhysicalNumber
public import TFIMCKG.EntropyPairSummation
public import TFIMCKG.TransportStretchedTail

/-! A rank- and volume-uniform entropy estimate for a true pair of
physical modular-filter endpoints, starting with the dimension-free
single-pair inequality of Chen--Ding--Lu. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open MeasureTheory

abbrev TFIMExcitationFrame (L : ℕ) := EuclideanSpace ℂ (ExcConfig (Site L)) ≃ₗᵢ[ℂ]
  EuclideanSpace ℂ (SpinConfig (Site L)×SpinConfig (Site L))

/-- Only the vacuum identity and the usual reverse, one-site Pauli
localization; neither a complete bound nor any entropy comparison. -/
def RegionalTransportFrame {L : ℕ} (b : Boundary) (K g : ℝ) (W : TFIMExcitationFrame L) (U : ℝ) : Prop :=
  let R := entropyGibbsFourthUnit (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
  W (WithLp.toLp 2 (Pi.single (0 : ExcConfig (Site L)) (1:ℂ))) =
      gaussianVectorizeEquiv _ ((R : SpinCutMatrix (Site L))*(R : SpinCutMatrix (Site L))) ∧
  ∀ (y : Site L) (a k : Bool) (w : ℕ),∃ V : SpinCutMatrix (Site L×Bool),
    V∈spinCutAlgebra (excitationPairedSet (spinLightConeBall b y w) : Set (Site L×Bool)) ∧
    ‖(excitationTransportOnPaired W).symm (regionalXZ (y,a) k)-V‖≤U/(1+(w:ℝ))^8

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def entropyFilteredEndpointNorm {Q : Matrix n n ℂ} (H : Q.IsHermitian) (A Y : Matrix n n ℂ) (t : ℝ) : ℝ :=
  let R := entropyGibbsFourthUnit Q H
  ‖gaussianVectorizeEquiv n (entropyWeightedComm R (entropyModularFilter H A t) Y)‖

theorem entropyFilteredEndpointNorm_sq {Q : Matrix n n ℂ} (H : Q.IsHermitian) (A Y : Matrix n n ℂ) (t : ℝ) :
    (entropyFilteredEndpointNorm H A Y t)^2 =
      entropyTransportHSquared (entropyWeightedComm (entropyGibbsFourthUnit Q H) (entropyModularFilter H A t) Y) := by
  rw [entropyFilteredEndpointNorm,gaussianVectorize_norm_sq,entropyTransportHSquared,trace_conjTranspose_mul_eq_gaussianHSNormSq,Complex.ofReal_re]

theorem continuous_entropyFilteredEndpointNorm {Q : Matrix n n ℂ} (H : Q.IsHermitian) (A Y : Matrix n n ℂ) :
    Continuous (entropyFilteredEndpointNorm H A Y) := by
  let R := entropyGibbsFourthUnit Q H
  have ht : Continuous (heisenbergTime Q (entropyBareFilter Q A)) := continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_heisenbergTime_cut Q _ t).continuousAt
  have hf : Continuous (entropyModularFilter H A) := by
    simp only [show entropyModularFilter H A = fun t=>heisenbergTime Q (entropyBareFilter Q A) (-t/2) from funext (entropyModularFilter_eq H A)]
    exact ht.comp (continuous_id.neg.div_const 2)
  have hB : Continuous (fun t=>entropyWeightedComm R (entropyModularFilter H A t) Y) :=
    (((continuous_const.mul hf).mul continuous_const).mul continuous_const).sub
      (continuous_const.mul ((continuous_const.mul hf).mul continuous_const))
  exact (((gaussianVectorizeEquiv n).toLinearMap.continuous_of_finiteDimensional).comp hB).norm

def entropyEndpointIntegral {Q : Matrix n n ℂ} (H : Q.IsHermitian) (A Y : Matrix n n ℂ) : ℝ :=
  ∫t,entropyPairWeight 4 t*entropyFilteredEndpointNorm H A Y t

universe uCol

/-- Pair norm integration for the literal physical H/C endpoint columns,
with no assumed joint norm or continuity, only the single-pair entropy
derivative estimate, the physical moment bounds, and the scalar frame. -/
theorem tfim_physical_pair_integral :
    ∃ D : ℝ,0≤D ∧ ∀ (L : ℕ) (b : Boundary) (K g U : ℝ) (W : TFIMExcitationFrame L),
    0≤U → RegionalTransportFrame b K g W U →
    ∀ {κ : Type uCol} [Fintype κ] (A B : Site L→κ→SpinCutMatrix (Site L)) (Z₁ Z₂ : ℝ),0≤Z₁ → 0≤Z₂ →
    (∀ x t, regionalEntropyHSBound b x K g 4 false (A x) ((1+|t|)^4*Z₁) t) →
    (∀ x t, regionalEntropyHSBound b x K g 4 true (B x) ((1+|t|)^4*Z₂) t) →
    ∀(Y : SpinCutMatrix (Site L)) (δ : Site L×κ→ℝ) (c : ℝ),0≤c →
    let H := hamiltonian_isHermitian L b K g
    (∀p, |δ p| ≤ c*entropyEndpointIntegral H (A p.1 p.2) Y*entropyEndpointIntegral H (B p.1 p.2) Y) →
    |∑p,δ p| ≤ c*D*(1+U)^2*Z₁*Z₂*excitationTransportedNumber W Y := by
  classical
  obtain ⟨D,hD,hn⟩ := tfim_weighted_number_of_scalar_transport.{uCol}
  refine ⟨((2:ℝ)^4*Real.pi)^2*D^2,by positivity,?_⟩
  intro L b K g U W hU hf κ _ A B Z₁ Z₂ hZ₁ hZ₂ hA hB Y δ c hc H hδ
  obtain ⟨hv,ht⟩ := hf
  let F (P : Site L→κ→SpinCutMatrix (Site L)) (p : Site L×κ) := entropyFilteredEndpointNorm H (P p.1 p.2) Y
  have hN (sk : Bool) (P : Site L→κ→SpinCutMatrix (Site L)) (Z : ℝ) (hZ : 0≤Z)
      (hP : ∀ x t, regionalEntropyHSBound b x K g 4 sk (P x) ((1+|t|)^4*Z) t) (t : ℝ) :
      ∑p,(F P p t)^2 ≤ ((D*(1+U)*Z)*(1+|t|)^4)^2*excitationTransportedNumber W Y := by
    rw [Fintype.sum_prod_type]
    simp only [F,entropyFilteredEndpointNorm_sq]
    have hh := hn L b K g W U hU hv ht P sk _ t (by positivity) (fun x=>hP x t) Y
    rw [←excitationTransportedNumber_eq_expectation] at hh
    rw [show D*(1+U)*((1+|t|)^4*Z)=D*(1+U)*Z*(1+|t|)^4 by ring] at hh
    exact hh
  have hpos : 0≤excitationTransportedNumber W Y := Finset.sum_nonneg (fun _ _=>by positivity)
  have hh := entropy_pair_sum_from_number_bound 4 (F A) (F B) δ (D*(1+U)*Z₁) (D*(1+U)*Z₂)
    (excitationTransportedNumber W Y) c (by positivity) (by positivity) hpos hc
    (fun p=>continuous_entropyFilteredEndpointNorm ..) (fun p=>continuous_entropyFilteredEndpointNorm ..)
    (hN _ _ _ hZ₁ hA) (hN _ _ _ hZ₂ hB) hδ
  exact hh.trans_eq (by ring)

end TFIMCKG
