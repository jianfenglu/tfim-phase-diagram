module
public import TFIMCKG.OrderedSignedWorldlineComparison
public import TFIMCKG.OrderedSparseTiltMesh
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Fixed-box continuum transfer for an actual signed exterior field.
Only the common unweighted periodic-time law and Riemann convergence
of the true finite-box time integrals enter; no DLR domination or
thermodynamic convergence is used in the transfer. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval

variable {Ω : Type*} [MeasurableSpace Ω]

def orderedWorldlineTiltMean (ν : Measure Ω) (E F : Ω→ℝ) : ℝ :=
  (∫ω, Real.exp (E ω)*F ω ∂ν)/(∫ω, Real.exp (E ω) ∂ν)

theorem orderedWorldlineTiltMean_tendsto (ν : Measure Ω) [IsProbabilityMeasure ν]
    (EN FN : ℕ→Ω→ℝ) (E F : Ω→ℝ) (C B : ℝ) (hB : 0≤B)
    (hme : ∀ N,Measurable (EN N)) (hmf : ∀ N,Measurable (FN N))
    (hme' : Measurable E) (hmf' : Measurable F)
    (hEb : ∀ N,∀ᵐ ω ∂ν, |EN N ω|≤C) (hFb : ∀ N,∀ᵐ ω ∂ν, |FN N ω|≤B)
    (hEb' : ∀ᵐ ω ∂ν, |E ω|≤C)
    (hElim : ∀ᵐ ω ∂ν, Tendsto (fun N=>EN N ω) atTop (𝓝 (E ω)))
    (hFlim : ∀ᵐ ω ∂ν, Tendsto (fun N=>FN N ω) atTop (𝓝 (F ω))) :
    Tendsto (fun N=>orderedWorldlineTiltMean ν (EN N) (FN N)) atTop
      (𝓝 (orderedWorldlineTiltMean ν E F)) := by
  have hD : ∀ᵐ ω ∂ν, Tendsto (fun N=>Real.exp (EN N ω)) atTop (𝓝 (Real.exp (E ω))) := by
    filter_upwards [hElim] with ω hω
    exact (Real.continuous_exp.continuousAt : ContinuousAt Real.exp (E ω)).tendsto.comp hω
  have hN : ∀ᵐ ω ∂ν,
      Tendsto (fun N=>Real.exp (EN N ω)*FN N ω) atTop (𝓝 (Real.exp (E ω)*F ω)) := by
    filter_upwards [hD,hFlim] with ω he hf
    exact he.mul hf
  have hDb (N : ℕ) : ∀ᵐ ω ∂ν, ‖Real.exp (EN N ω)‖≤Real.exp C := by
    filter_upwards [hEb N] with ω hω
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp hω).2
  have hNb (N : ℕ) : ∀ᵐ ω ∂ν, ‖Real.exp (EN N ω)*FN N ω‖≤Real.exp C*B := by
    filter_upwards [hDb N,hFb N] with ω he hf
    rw [norm_mul,Real.norm_eq_abs (FN N ω)]
    exact mul_le_mul he hf (abs_nonneg _) (Real.exp_pos _).le
  have hi : Integrable (fun ω=>Real.exp (E ω)) ν := by
    apply (integrable_const (Real.exp C)).mono' (Real.measurable_exp.comp hme').aestronglyMeasurable
    filter_upwards [hEb'] with ω hω
    change ‖Real.exp (E ω)‖ ≤ Real.exp C
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp hω).2
  have hp : 0<∫ω,Real.exp (E ω) ∂ν := by
    have he : ∀ᵐ ω ∂ν, Real.exp (-C)≤Real.exp (E ω) := by
      filter_upwards [hEb'] with ω hω
      exact Real.exp_le_exp.mpr (abs_le.mp hω).1
    have h := integral_mono_ae (integrable_const (Real.exp (-C))) hi he
    exact (Real.exp_pos _).trans_le (by simpa using h)
  have hDen := tendsto_integral_filter_of_dominated_convergence (fun _=>Real.exp C)
    (Eventually.of_forall fun N=>(Real.measurable_exp.comp (hme N)).aestronglyMeasurable)
    (Eventually.of_forall hDb) (integrable_const _) hD
  have hNum := tendsto_integral_filter_of_dominated_convergence (fun _=>Real.exp C*B)
    (Eventually.of_forall fun N=>((Real.measurable_exp.comp (hme N)).mul (hmf N)).aestronglyMeasurable)
    (Eventually.of_forall hNb) (integrable_const _) hN
  exact hNum.div hDen hp.ne'

variable {V E H : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [Fintype H]

def orderedWorldlineSignedEnergy (s d : E→V) (collar : H→V) (K : ℝ)
    (path : V→ℝ→Bool) (ext : H→ℝ→Bool) : ℝ :=
  K * ((∑ e,∫ t in (0:ℝ)..1, spin (path (s e) t)*spin (path (d e) t)) +
       (∑ h,∫ t in (0:ℝ)..1, spin (path (collar h) t)*spin (ext h t)))

def orderedWorldlineStepTime (M : ℕ) (i : Fin (M+1)) : ℝ := i.val/((M:ℝ)+1)

def orderedWorldlineRead (path : Ω→V→ℝ→Bool) (M : ℕ) (ω : Ω) :
    SpinConfig (GraphFKVertex V M) :=
  fun z => path ω z.1 (orderedWorldlineStepTime M z.2)

def orderedWorldlineSignedMeshEnergy (M : ℕ) (s d : E→V) (collar : H→V) (K : ℝ)
    (ext : H→ℝ→Bool) (a : SpinConfig (GraphFKVertex V M)) : ℝ :=
  (∑ e,∑ j : Fin (M+1), K/((M:ℝ)+1)*spin (a (s e,j))*spin (a (d e,j))) +
  (∑ h,∑ j : Fin (M+1), K/((M:ℝ)+1)*spin (a (collar h,j))*
    spin (ext h (orderedWorldlineStepTime M j)))

/-- Exact registration of a fixed signed-field kernel: the probability
before introducing spatial interactions is independent periodic temporal
bridges. In this interface the weighted mesh expectation is an exact
equality, not a comparison or an asserted limit. It can be supplied from
the product one-site cyclic transfer identity (source note). -/
def OrderedWorldlineSignedMeshRegistration
    (ν : Measure Ω) (path : Ω→V→ℝ→Bool) (s d : E→V) (collar : H→V)
    (K g : ℝ) (ext : H→ℝ→Bool) : Prop :=
  ∀ M (F : SpinConfig (GraphFKVertex V M)→ℝ),
    orderedSignedWorldlineMeshMean M s d collar K g
      (fun h j=>ext h (orderedWorldlineStepTime M j)) F =
      orderedWorldlineTiltMean ν
        (fun ω=>orderedWorldlineSignedMeshEnergy M s d collar K ext (orderedWorldlineRead path M ω))
        (fun ω=>F (orderedWorldlineRead path M ω))

/-- The continuum conditional kernel for signed exterior paths lies
between the finite-minus and finite-plus kernels. The only limiting
hypotheses are exact fixed-volume discretization of signed/constant
fields, plus bounded Riemann convergence of the energies and tests. -/
theorem orderedWorldline_continuum_sandwich
    (ν : Measure Ω) [IsProbabilityMeasure ν] (path : Ω→V→ℝ→Bool)
    (s d : E→V) (collar : H→V) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (ext : H→ℝ→Bool) (FM : (M : ℕ)→SpinConfig (GraphFKVertex V M)→ℝ) (F : Ω→ℝ)
    (hInc : ∀ M a b,disorderedSpinOrdered a b→FM M a≤FM M b)
    (reg : OrderedWorldlineSignedMeshRegistration ν path s d collar K g ext)
    (regP : OrderedWorldlineSignedMeshRegistration ν path s d collar K g (fun _ _=>true))
    (regM : OrderedWorldlineSignedMeshRegistration ν path s d collar K g (fun _ _=>false))
    (hlim : ∀ ext' : H→ℝ→Bool, ext'=ext ∨ ext'=(fun _ _=>true) ∨ ext'=(fun _ _=>false) →
      Tendsto (fun M => orderedWorldlineTiltMean ν
        (fun ω=>orderedWorldlineSignedMeshEnergy M s d collar K ext' (orderedWorldlineRead path M ω))
        (fun ω=>FM M (orderedWorldlineRead path M ω))) atTop
      (𝓝 (orderedWorldlineTiltMean ν (fun ω=>orderedWorldlineSignedEnergy s d collar K (path ω) ext') F))) :
    orderedWorldlineTiltMean ν
      (fun ω=>orderedWorldlineSignedEnergy s d collar K (path ω) (fun _ _=>false)) F≤
      orderedWorldlineTiltMean ν (fun ω=>orderedWorldlineSignedEnergy s d collar K (path ω) ext) F ∧
    orderedWorldlineTiltMean ν (fun ω=>orderedWorldlineSignedEnergy s d collar K (path ω) ext) F≤
      orderedWorldlineTiltMean ν
        (fun ω=>orderedWorldlineSignedEnergy s d collar K (path ω) (fun _ _=>true)) F := by
  have h := hlim ext (Or.inl rfl)
  have hp := hlim (fun _ _=>true) (Or.inr (Or.inl rfl))
  have hm := hlim (fun _ _=>false) (Or.inr (Or.inr rfl))
  constructor
  · apply le_of_tendsto_of_tendsto' hm h
    intro M
    rw [← regM M,← reg M]
    exact (orderedSignedWorldlineMeshMean_sandwich M s d collar K g hK hg _ _ (hInc M)).1
  · apply le_of_tendsto_of_tendsto' h hp
    intro M
    rw [← reg M,← regP M]
    exact (orderedSignedWorldlineMeshMean_sandwich M s d collar K g hK hg _ _ (hInc M)).2

end TFIMCKG
