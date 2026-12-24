module
public import TFIMCKG.OrderedHardPinRectKernel
public import TFIMCKG.OrderedWorldlineConstantSparseKernel

/-! The conditional comparison uses only the actual signed thermodynamic
DLR density and finite-jump path support. The normalized finite
reference and the signed Riemann data are supplied by the actual
common Poisson model, not new premises. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators NNReal

variable {V E H Ω : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype E] [Fintype H]
variable [m₀ : MeasurableSpace Ω]

def orderedUniformPoissonRate (V : Type) [Fintype V] (g : ℝ≥0) : ℝ≥0 := (Fintype.card V)*g

def orderedUniformPoissonTag (V : Type) [Fintype V] (_ : V) : ℝ≥0 := 1/(Fintype.card V:ℝ≥0)

theorem orderedUniformPoissonTag_sum (V : Type) [Fintype V] [Nonempty V] :
    ∑ x,orderedUniformPoissonTag V x=1 := by
  have h : (Fintype.card V:ℝ≥0)≠0 := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card V).ne'
  simp only [orderedUniformPoissonTag,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [div_eq_mul_inv,one_mul,mul_inv_cancel₀ h]

theorem orderedUniformPoissonRate_tag (V : Type) [Fintype V] [Nonempty V] (g : ℝ≥0) (x : V) :
    orderedUniformPoissonRate V g*orderedUniformPoissonTag V x=g := by
  have h : (Fintype.card V:ℝ≥0)≠0 := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card V).ne'
  unfold orderedUniformPoissonRate orderedUniformPoissonTag
  rw [div_eq_mul_inv,one_mul]
  calc
    _ = ((Fintype.card V:ℝ≥0)*(Fintype.card V:ℝ≥0)⁻¹)*g := by ac_rfl
    _ = g := by rw [mul_inv_cancel₀ h,one_mul]

def orderedUniformPoissonWorldline (V : Type) [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (g : ℝ≥0) : Measure (OrderedPoissonWorldlineSample V) :=
  orderedPoissonWorldlineBridge (orderedUniformPoissonRate V g) (orderedUniformPoissonTag V)

theorem orderedActualPoissonSigned_envelopes
    (μ : Measure Ω) (outside : MeasurableSpace Ω) (g : ℝ≥0) (hg : 0<(g:ℝ))
    (s d : E→V) (h : H→V) (K : ℝ) (hK : 0≤K)
    (ext : Ω→H→ℝ→Bool) (Fglobal : Ω→ℝ)
    (FM : (M : ℕ)→SpinConfig (GraphFKVertex V M)→ℝ) (F : OrderedPoissonWorldlineSample V→ℝ)
    (T : OrderedWorldlineRawTestRiemann (orderedUniformPoissonWorldline V g)
      orderedPoissonWorldlinePath FM F)
    (hInc : ∀ M a b,disorderedSpinOrdered a b→FM M a≤FM M b)
    (hExt : ∀ᵐ w ∂μ,∀ j,OrderedFiniteJump (fun t=>spin (ext w j t)))
    (hDLR : OrderedNearestNeighborWorldlineDLR (m₀:=m₀) μ outside
      (orderedUniformPoissonWorldline V g) orderedPoissonWorldlinePath s d h K ext Fglobal F) :
    ∀ᵐ w ∂μ,
      orderedWorldlineTiltMean (orderedUniformPoissonWorldline V g)
        (fun a=>orderedWorldlineSignedEnergy s d h K (orderedPoissonWorldlinePath a) (fun _ _=>false)) F≤
        MeasureTheory.condExp (m₀:=m₀) outside μ Fglobal w ∧
      MeasureTheory.condExp (m₀:=m₀) outside μ Fglobal w≤
      orderedWorldlineTiltMean (orderedUniformPoissonWorldline V g)
        (fun a=>orderedWorldlineSignedEnergy s d h K (orderedPoissonWorldlinePath a) (fun _ _=>true)) F := by
  let ν := orderedUniformPoissonWorldline V g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum V) g (orderedUniformPoissonRate_tag V g)
  have h0 : OrderedWorldlineUnweightedMeshRegistration ν orderedPoissonWorldlinePath s d (g:ℝ) :=
    orderedWorldlineUnweightedMeshRegistration_actualPoisson s d _ _
      (orderedUniformPoissonTag_sum V) g (orderedUniformPoissonRate_tag V g) hg
  have hReg (q : H→ℝ→Bool) : OrderedWorldlineSignedMeshRegistration ν orderedPoissonWorldlinePath s d h K (g:ℝ) q :=
    orderedWorldlineSignedMeshRegistration_of_unweighted ν orderedPoissonWorldlinePath s d h K (g:ℝ) q h0
  let Rp := Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d h K (fun _ _=>true)
    (fun _=>orderedFiniteJump_const (spin true)))
  let Rm := Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d h K (fun _ _=>false)
    (fun _=>orderedFiniteJump_const (spin false)))
  refine orderedNearestNeighborWorldlineDLR_envelopes (m₀:=m₀) μ outside ν orderedPoissonWorldlinePath
    s d h K (g:ℝ) hK hg ext Fglobal FM F hInc hDLR Rp Rm T (hReg _) (hReg _) ?_
  filter_upwards [hExt] with w hw
  exact ⟨hReg _,orderedPoissonPhysicalSignedRiemann ν s d h K _ hw⟩

end TFIMCKG
