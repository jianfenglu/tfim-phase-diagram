module
public import TFIMCKG.FieldCutThreshold
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Topology.Algebra.Monoid

/-! Scalar registration of the actual positive *longitudinal*-field
magnetization across the BG normalization. This does not identify the
zero-field spatial plus Gibbs law; that is a separate wired FK fact. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set
open scoped Topology Pointwise

/-- Fixed period beta=g, cut rate delta=1 and bridge/cut ratio rho.
A physical spin-exponent field gamma corresponds to dimensionless g*gamma.
The first limit is at fixed positive gamma, on the actual native free
centered boxes. BG's boundary-independence at positive field supplies
this registration once the finite Hamiltonian has been matched. -/
structure OrderedBGFieldRegistration (g : ℝ) (M : ℝ→ℝ→ℝ) (m : ℝ→ℝ) : Prop where
  volume : ∀ ρ,0≤ρ → ∀ γ,0<γ →
    Tendsto (fun R=>thermalCenteredMean R (g*ρ/2) g (g*γ)) atTop (𝓝 (M ρ γ))
  field : ∀ ρ,0≤ρ → Tendsto (M ρ) (𝓝[>] (0:ℝ)) (𝓝 (m ρ))

theorem ordered_BG_registered_magnetization
    (g ρ : ℝ) (hg : 0<g) (hρ : 0≤ρ) (M : ℝ→ℝ→ℝ) (m : ℝ→ℝ)
    (hBG : OrderedBGFieldRegistration g M m) :
    HasThermalMagnetization (g*ρ/2) g (m ρ) := by
  refine ⟨fun v=>M ρ (v/g),?_,?_⟩
  · intro v hv
    have h := hBG.volume ρ hρ (v/g) (div_pos hv hg)
    have he : g*(v/g)=v := by field_simp [hg.ne']
    simpa only [he] using h
  · have hscale : Tendsto (fun v : ℝ=>v/g) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      simpa only [div_eq_mul_inv,zero_mul,id_eq] using
        (Filter.TendstoNhdsWithinIoi.mul_const (b:=g⁻¹) (inv_pos.mpr hg)
          (tendsto_id : Tendsto (fun v : ℝ=>v) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ))))
    exact (hBG.field ρ hρ).comp hscale

theorem ordered_BG_registered_magnetization_eq
    (g ρ : ℝ) (hg : 0<g) (hρ : 0≤ρ) (M : ℝ→ℝ→ℝ) (m : ℝ→ℝ)
    (hBG : OrderedBGFieldRegistration g M m) :
    tfimThermalMagnetization (g*ρ/2) g=m ρ := by
  have hK : 0≤g*ρ/2 := by positivity
  have h := ordered_BG_registered_magnetization g ρ hg hρ M m hBG
  have h' := tfimThermalMagnetization_limit hK hg.le
  exact le_antisymm (h'.compare h hK le_rfl hg.le le_rfl)
    (h.compare h' hK le_rfl hg.le le_rfl)

def orderedBGPositiveSet (m : ℝ→ℝ) : Set ℝ := {ρ | 0≤ρ ∧ 0<m ρ}

theorem ordered_BG_thermalOrderedSet_eq
    (g : ℝ) (hg : 0<g) (M : ℝ→ℝ→ℝ) (m : ℝ→ℝ)
    (hBG : OrderedBGFieldRegistration g M m) :
    thermalOrderedSet g=(g/2) • orderedBGPositiveSet m := by
  ext K
  change K∈thermalOrderedSet g ↔ ∃ ρ∈orderedBGPositiveSet m,(g/2) • ρ=K
  constructor
  · intro hK
    let ρ := 2*K/g
    have hρ : 0≤ρ := div_nonneg (mul_nonneg (by norm_num) hK.1) hg.le
    have he : g*ρ/2=K := by dsimp [ρ]; field_simp [hg.ne']
    have hpos := (thermalOrderedSet_iff hK.1 hg.le).1 hK
    rw [←he,ordered_BG_registered_magnetization_eq g ρ hg hρ M m hBG] at hpos
    refine ⟨ρ,⟨hρ,hpos⟩,?_⟩
    change g/2*ρ=K
    exact (by ring : g/2*ρ=g*ρ/2).trans he
  · rintro ⟨ρ,⟨hρ,hp⟩,hK⟩
    have hK' : g*ρ/2=K := by
      change g/2*ρ=K at hK
      exact (by ring : g*ρ/2=g/2*ρ).trans hK
    have hKg : 0≤g*ρ/2 := by positivity
    rw [←hK']
    apply (thermalOrderedSet_iff hKg hg.le).2
    rwa [ordered_BG_registered_magnetization_eq g ρ hg hρ M m hBG]

theorem ordered_BG_thermalCriticalCoupling_eq
    (g : ℝ) (hg : 0<g) (M : ℝ→ℝ→ℝ) (m : ℝ→ℝ)
    (hBG : OrderedBGFieldRegistration g M m) :
    tfimThermalCriticalCoupling g=(g/2)*sInf (orderedBGPositiveSet m) := by
  unfold tfimThermalCriticalCoupling
  rw [ordered_BG_thermalOrderedSet_eq g hg M m hBG,
    Real.sInf_smul_of_nonneg (by positivity : 0≤g/2),smul_eq_mul]

end TFIMCKG
