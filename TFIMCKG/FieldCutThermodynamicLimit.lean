module
public import TFIMCKG.FieldCutPhaseBoundary
public import TFIMCKG.FieldCutDomainMonotonicity
public import TFIMCKG.CriticalOuterBonds
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.AtTopBotIxx
/-! The two limits defining spontaneous magnetization actually exist for every
ferromagnetic coupling and every transverse field, including zero. The proof
uses the same free centered squares and positive longitudinal source as the
physical definition. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology BigOperators Classical

theorem fieldCut_ghostQuantum_mem_unit {V E:Type*} [Fintype V] [Fintype E]
    (s d:E→V) (K g v:ℝ) (hK:0≤K) (hg:0≤g) (hv:0≤v) (x:V) :
    ghostPinnedQuantumMean s d id (fun _=>K) (fun _=>v) g x ∈ Set.Icc 0 1 := by
  let f:= fun t:ℝ=>ghostPinnedQuantumMean s d id (fun _=>K) (fun _=>v) t x
  have H (t:ℝ) (ht:0<t) : f t ∈ Set.Icc 0 1 := by
    apply isClosed_Icc.mem_of_tendsto (ghost_trotterMean_tendsto_pinnedQuantum s d id (fun _=>K) (fun _=>v) t ht x)
    apply Eventually.of_forall;intro M
    refine ⟨ghostTrotterMean_nonneg M s d id _ _ _ ht (fun _=>hK) (fun _=>hv) x 0,?_⟩
    let S:=ghostTrotterSrc (n:=M) s (id:V→V)
    let D:=ghostTrotterDst (n:=M) (H:=V) d
    let J:=ghostTrotterStrength (V:=V) M (fun _:E=>K) t (fun _:V=>v)
    have hJ : ∀e,0≤J e := by
      rintro (e|e)
      · exact graphFKCoupling_nonneg M (fun _:E=>K) t ht (fun _=>hK) e
      · exact div_nonneg hv (by positivity)
    apply (div_le_one (fkFreePartition_pos S D J hJ)).mpr
    unfold fkFreePartition
    exact Finset.sum_le_sum (fun ω _=>mul_le_of_le_one_right
      (fkFreeBondMarginal_nonneg S D J hJ ω) (by dsimp only;split <;> norm_num))
  rcases hg.eq_or_lt with h|h
  · subst g
    let ε (n:ℕ):ℝ:=1/((n:ℝ)+1)
    have hε : Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    exact isClosed_Icc.mem_of_tendsto ((ghostPinnedQuantumMean_field_continuous s d id _ _ x).continuousAt.tendsto.comp hε)
      (Eventually.of_forall (fun n=>H (ε n) (by dsimp [ε];positivity)))
  · exact H g h

theorem thermalCenteredMean_mem_unit (R:ℕ) {K g v:ℝ} (hK:0≤K) (hg:0≤g) (hv:0≤v) :
    thermalCenteredMean R K g v ∈ Set.Icc 0 1 := by
  unfold thermalCenteredMean;rw [←fieldGhost_quantumMean_eq]
  exact fieldCut_ghostQuantum_mem_unit _ _ _ _ _ hK hg hv _

theorem thermalCenteredMean_volume_mono {K g v:ℝ} (hK:0≤K) (hg:0≤g) (hv:0≤v) :
    Monotone (fun R:ℕ=>thermalCenteredMean R K g v) := by
  intro r R he
  rcases he.eq_or_lt with he|h
  · subst R;exact le_rfl
  let a:=criticalCenteredEmbedding h
  let f : SpinSpatialBond (2*r+1) .free ↪ SpinSpatialBond (2*R+1) .free :=
    ⟨fun e=>criticalSplitBondEquiv h (.inl (.inl e)),fun _ _ he=>Sum.inl.inj (Sum.inl.inj ((criticalSplitBondEquiv h).injective he))⟩
  have hs (e:SpinSpatialBond (2*r+1) .free) :=
    criticalSplitBond_incidence h (.inl (.inl e))
  have hc : a (criticalBoxCenter r)=criticalBoxCenter R := by
    apply Prod.ext <;> apply Fin.ext <;> change R-r+r=R <;> omega
  change tfimLongitudinalFiniteMean _ .free K g v (criticalBoxCenter r) ≤ tfimLongitudinalFiniteMean _ .free K g v (criticalBoxCenter R)
  rw [←hc,←fieldGhost_quantumMean_eq,←fieldGhost_quantumMean_eq]
  exact fieldCut_ghostQuantum_le_domain a f _ _ _ _ hs K g v hK hg hv _

def thermalInfinitePositiveField (K g v:ℝ) : ℝ := ⨆R:ℕ,thermalCenteredMean R K g v

def tfimThermalMagnetization (K g:ℝ) : ℝ :=
  ⨅v:Set.Ioi (0:ℝ),thermalInfinitePositiveField K g v

theorem thermalPositiveField_tendsto {K g v:ℝ} (hK:0≤K) (hg:0≤g) (hv:0≤v) :
    Tendsto (fun R:ℕ=>thermalCenteredMean R K g v) atTop (𝓝 (thermalInfinitePositiveField K g v)) := by
  apply tendsto_atTop_ciSup (thermalCenteredMean_volume_mono hK hg hv)
  exact ⟨1,by rintro _ ⟨R,rfl⟩;exact (thermalCenteredMean_mem_unit R hK hg hv).2⟩

theorem tfimThermalMagnetization_limit {K g:ℝ} (hK:0≤K) (hg:0≤g) :
    HasThermalMagnetization K g (tfimThermalMagnetization K g) := by
  refine ⟨thermalInfinitePositiveField K g,fun v hv=>thermalPositiveField_tendsto hK hg hv.le,?_⟩
  apply (tendsto_comp_coe_Ioi_atBot (a:=(0:ℝ))).mp
  apply tendsto_atBot_ciInf
  · intro v w hvw
    exact le_of_tendsto_of_tendsto' (thermalPositiveField_tendsto hK hg v.property.le)
      (thermalPositiveField_tendsto hK hg w.property.le)
      (fun R=>tfimLongitudinalFiniteMean_order _ _ hK le_rfl hg le_rfl v.property.le hvw _)
  · refine ⟨0,?_⟩
    rintro _ ⟨v,rfl⟩
    exact ge_of_tendsto' (thermalPositiveField_tendsto hK hg v.property.le)
      (fun R=>(thermalCenteredMean_mem_unit R hK hg v.property.le).1)

theorem tfimThermalMagnetization_parameter_order {K P g g':ℝ}
    (hK:0≤K) (hP:K≤P) (hg:0≤g) (hg':g≤g') :
    tfimThermalMagnetization K g' ≤ tfimThermalMagnetization P g :=
  (tfimThermalMagnetization_limit hK (hg.trans hg')).compare
    (tfimThermalMagnetization_limit (hK.trans hP) hg) hK hP hg hg'

theorem tfimThermalCriticalCoupling_field_order {g g':ℝ} (hg:0≤g) (hg':g≤g')
    (hOrd:(thermalOrderedSet g').Nonempty) :
    tfimThermalCriticalCoupling g ≤ tfimThermalCriticalCoupling g' :=
  tfimThermalCriticalCoupling_mono hg hg' (fun _ hK=>⟨_,tfimThermalMagnetization_limit hK hg⟩) hOrd
end TFIMCKG
