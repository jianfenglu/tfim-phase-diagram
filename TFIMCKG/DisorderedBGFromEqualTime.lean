module
public import TFIMCKG.DisorderedSafeSiteStaticInput
public import TFIMCKG.CriticalFKImaginaryTime

/-! Reduce the static BG premise to true equal-time Born clustering.
The entire time extension is obtained from the original q=2 finite FK
measure, then the same normalized moving-slice Trotter limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology BigOperators Classical

/-- Only equal-time two-spin functions are required in this supplier. -/
def DisorderedFreeSquareEqualTimeDecay (K g C ξ : ℝ) : Prop :=
  ∀ (R : ℕ) (x y : Site R),
    criticalBornCorrelation R .free K g x y≤
      C*Real.exp (-(disorderedLatticeDistance .free x y:ℝ)/ξ)

/-- True arbitrary marked times on the physical finite mesh. -/
theorem disorderedBG_fk_mesh_marked_tendsto (L : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0<g) (x y : Site L) (u : ℝ) (k : (n : ℕ)→Fin (n+1))
    (hk : Tendsto (fun n : ℕ=>((k n).val:ℝ)*((n:ℝ)+1)⁻¹) atTop (𝓝 u)) :
    Tendsto (fun n=>fkCriticalMeshCorrelation L n b K g x y (k n)) atTop
      (𝓝 (tfimCriticalTraceCorrelation L b K g x y u)) := by
  have ht := tfimTrotter_twoInsertionTrace_tendsto L b K g (pauliZ x) (pauliZ y)
    (fun n=>(k n).val) u (fun n=>(k n).isLt.le) hk
  apply ht.congr
  intro n
  exact (fkCriticalMeshCorrelation_eq_trace L n b K g hg x y (k n)).symm

theorem disorderedBGRightTime_lt {u : ℝ} (hu : u≤1) (n : ℕ) :
    criticalRightMeshTime (n+1) u<n+1 := by
  have hceil : ⌈((n+1 : ℕ):ℝ)*u⌉₊≤n+1 :=
    Nat.ceil_le.2 (mul_le_of_le_one_right (by positivity) hu)
  unfold criticalRightMeshTime
  omega

theorem disorderedBG_fk_mesh_rightTime_tendsto (L : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0<g) (x y : Site L) (u : ℝ) (hu : u∈Set.Icc (0:ℝ) 1) :
    Tendsto (fun n=>fkCriticalMeshCorrelation L n b K g x y
      ⟨criticalRightMeshTime (n+1) u,disorderedBGRightTime_lt hu.2 n⟩) atTop
      (𝓝 (tfimCriticalTraceCorrelation L b K g x y u)) :=
  disorderedBG_fk_mesh_marked_tendsto L b K g hg x y u _ (criticalRightMeshTime_tendsto hu.1)

/-- A single fully open temporal rod gives a uniform multiplicative
comparison between arbitrary imaginary-time and measured Born pairs. -/
theorem disorderedBG_trace_le_equalTime_Born (L : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0≤K) (hg : 0<g) (x y : Site L) (u : ℝ) (hu : u∈Set.Icc (0:ℝ) 1) :
    tfimCriticalTraceCorrelation L b K g x y u≤
      Real.exp (2*g)*criticalBornCorrelation L b K g x y := by
  let k (n : ℕ) : Fin (n+1) := ⟨criticalRightMeshTime (n+1) u,disorderedBGRightTime_lt hu.2 n⟩
  have h₁ := (disorderedBG_fk_mesh_rightTime_tendsto L b K g hg x y u hu).mul_const (Real.exp (-2*g))
  have h₀ : Tendsto (fun n=>fkCriticalMeshCorrelation L n b K g x y 0) atTop
      (𝓝 (criticalBornCorrelation L b K g x y)) :=
    fkTrotterSameTimeConnection_tendsto L b K g hg x y
  have hcomp : tfimCriticalTraceCorrelation L b K g x y u*Real.exp (-2*g)≤
      criticalBornCorrelation L b K g x y := by
    refine le_of_tendsto_of_tendsto h₁ h₀ (Eventually.of_forall fun n=>?_ )
    exact fkTrotter_signal_to_sameTime b K g hK hg x y (k n)
      (fkCriticalMeshCorrelation_mem_unit L n b K g hK hg x y (k n)).1 le_rfl
  have he : Real.exp (2*g)*Real.exp (-2*g)=1 := by
    rw [←Real.exp_add,show 2*g+(-2*g)=0 by ring,Real.exp_zero]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-2*g))
  rw [mul_comm (Real.exp (2*g)),mul_assoc,he,mul_one]
  exact hcomp

/-- No imaginary-time clustering theorem is assumed. The same decay
length is kept; only the prefactor pays the exact rod-clear cost. -/
theorem disorderedFreeSquareBG_of_equalTime (K g C ξ : ℝ)
    (hK : 0≤K) (hg : 0<g) (hSpatial : DisorderedFreeSquareEqualTimeDecay K g C ξ) :
    DisorderedFreeSquareBG K g (Real.exp (2*g)*C) ξ := by
  intro R x y u hu
  calc
    _ ≤ Real.exp (2*g)*criticalBornCorrelation R .free K g x y :=
      disorderedBG_trace_le_equalTime_Born R .free K g hK hg x y u hu
    _ ≤ Real.exp (2*g)*(C*Real.exp (-(disorderedLatticeDistance .free x y:ℝ)/ξ)) :=
      mul_le_mul_of_nonneg_left (hSpatial R x y) (Real.exp_pos _).le
    _ = _ := (mul_assoc ..).symm

end TFIMCKG
