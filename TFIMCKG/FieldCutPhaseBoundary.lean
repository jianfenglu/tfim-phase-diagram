module
public import TFIMCKG.FieldCutLongitudinalGibbs
public import TFIMCKG.CriticalSquareSeparation
/-! Static phase boundary from the physical one-sided thermodynamic order
parameter.  No monotonicity of a quantum dynamical rate is asserted.
On fixed temperature rays, radial ordering requires an additional ratio
condition, explicitly isolated below. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology BigOperators Classical

def thermalCenteredMean (R:ℕ) (K g v:ℝ) : ℝ :=
  tfimLongitudinalFiniteMean (2*R+1) .free K g v (criticalBoxCenter R)

/-- Volume limit at strictly positive longitudinal field comes first;
the zero-field limit is from the positive side. -/
def HasThermalMagnetization (K g m:ℝ) : Prop :=
  ∃ M : ℝ→ℝ, (∀v:ℝ,0<v → Tendsto (fun R:ℕ=>thermalCenteredMean R K g v) atTop (𝓝 (M v))) ∧
    Tendsto M (𝓝[>] (0:ℝ)) (𝓝 m)

theorem HasThermalMagnetization.compare {K P g g' m m':ℝ}
    (hm:HasThermalMagnetization K g' m) (hm':HasThermalMagnetization P g m')
    (hK:0≤K) (hP:K≤P) (hg:0≤g) (hg':g≤g') : m≤m' := by
  obtain ⟨M,hM,hm⟩:=hm;obtain ⟨M',hM',hm'⟩:=hm'
  apply le_of_tendsto_of_tendsto hm hm'
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact le_of_tendsto_of_tendsto' (hM v hv) (hM' v hv) (fun R=>
    tfimLongitudinalFiniteMean_order (2*R+1) .free hK hP hg hg' (le_of_lt hv) le_rfl (criticalBoxCenter R))

def thermalOrderedSet (g:ℝ) : Set ℝ :=
  {K | 0≤K ∧ ∃ m:ℝ, 0<m ∧ HasThermalMagnetization K g m}

def tfimThermalCriticalCoupling (g:ℝ) : ℝ := sInf (thermalOrderedSet g)

theorem thermalOrdered_bddBelow (g:ℝ) : BddBelow (thermalOrderedSet g) := ⟨0,fun _ h=>h.1⟩

theorem thermalOrdered_field_subset {g g':ℝ} (hg:0≤g) (hg':g≤g')
    (hex:∀K:ℝ,0≤K → ∃m,HasThermalMagnetization K g m) :
    thermalOrderedSet g' ⊆ thermalOrderedSet g := by
  rintro K ⟨hK,m,hm,hmT⟩
  obtain ⟨n,hn⟩:=hex K hK
  exact ⟨hK,n,hm.trans_le (hmT.compare hn hK le_rfl hg hg'),hn⟩

theorem tfimThermalCriticalCoupling_mono {g g':ℝ} (hg:0≤g) (hg':g≤g')
    (hex:∀K:ℝ,0≤K → ∃m,HasThermalMagnetization K g m)
    (hOrd:(thermalOrderedSet g').Nonempty) :
    tfimThermalCriticalCoupling g ≤ tfimThermalCriticalCoupling g' :=
  le_csInf hOrd (fun _ h =>csInf_le (thermalOrdered_bddBelow g) (thermalOrdered_field_subset hg hg' hex h))

/-- Field cuts: below the classical threshold no transverse field orders;
at a strictly ordered point all weaker transverse fields remain ordered.
The thresholds here are the infima of the actual order-parameter sets. -/
theorem tfimThermal_horizontal_cuts {K g g':ℝ} (hg:0≤g) (hg':g≤g')
    (hex:∀u:ℝ,0≤u → ∃m,HasThermalMagnetization u g m) (hOrd:(thermalOrderedSet g').Nonempty) :
    (K < tfimThermalCriticalCoupling g → K < tfimThermalCriticalCoupling g') ∧
    (tfimThermalCriticalCoupling g' < K → tfimThermalCriticalCoupling g < K) := by
  have h:=tfimThermalCriticalCoupling_mono hg hg' hex hOrd
  exact ⟨fun hK=>hK.trans_le h,fun hK=>h.trans_lt hK⟩

/-- Exact sign test on a temperature ray. Equality is neither included in
the fast nor the ordered open regime. -/
theorem thermalRay_signs (c : ℝ→ℝ) {r K:ℝ} (hr:0<r) (hK:0<K) :
    (K<c (r*K) ↔ 1/r < c (r*K)/(r*K)) ∧
    (c (r*K)<K ↔ c (r*K)/(r*K)<1/r) ∧
    (K=c (r*K) ↔ 1/r = c (r*K)/(r*K)) := by
  have hrK:=mul_pos hr hK
  constructor
  · rw [lt_div_iff₀ hrK];field_simp
  constructor
  · rw [div_lt_iff₀ hrK];field_simp
  · rw [eq_div_iff hrK.ne'];field_simp

/-- The radial monotonicity hypothesis is *additional*. With it, knowing
the fast or slow side at one scale identifies the same side on the
corresponding part of the ray, not necessarily a unique critical point. -/
theorem tfimThermal_temperature_ray {r K P : ℝ} (hr:0<r) (hK:0<K) (hP:K≤P)
    (hratio:AntitoneOn (fun u:ℝ=>tfimThermalCriticalCoupling u/u) (Set.Ioi 0)) :
    (P<tfimThermalCriticalCoupling (r*P) → K<tfimThermalCriticalCoupling (r*K)) ∧
    (tfimThermalCriticalCoupling (r*K)<K → tfimThermalCriticalCoupling (r*P)<P) := by
  have hp:=hK.trans_le hP
  have hm:=hratio (mul_pos hr hK) (mul_pos hr hp) (mul_le_mul_of_nonneg_left hP hr.le)
  have hs:=thermalRay_signs tfimThermalCriticalCoupling hr hK
  have ht:=thermalRay_signs tfimThermalCriticalCoupling hr hp
  exact ⟨fun h=>hs.1.mpr ((ht.1.mp h).trans_le hm),fun h=>ht.2.1.mpr (hm.trans_lt (hs.2.1.mp h))⟩

theorem tfimThermal_temperature_ray_unique {r q:ℝ} (hr:0<r) (hq:0<q)
    (he:q=tfimThermalCriticalCoupling (r*q))
    (hu:∀t:ℝ,0<t → t=tfimThermalCriticalCoupling (r*t) → t=q)
    (hratio:AntitoneOn (fun u:ℝ=>tfimThermalCriticalCoupling u/u) (Set.Ioi 0)) :
    (∀K:ℝ,0<K → K<q → K<tfimThermalCriticalCoupling (r*K)) ∧
    (∀P:ℝ,q<P → tfimThermalCriticalCoupling (r*P)<P) := by
  constructor
  · intro K hK hKq
    rcases lt_trichotomy K (tfimThermalCriticalCoupling (r*K)) with h|h|h
    · exact h
    · exact (hKq.ne (hu K hK h)).elim
    · exact (he.not_gt ((tfimThermal_temperature_ray hr hK hKq.le hratio).2 h)).elim
  · intro P hqP
    rcases lt_trichotomy (tfimThermalCriticalCoupling (r*P)) P with h|h|h
    · exact h
    · exact (hqP.ne' (hu P (hq.trans hqP) h.symm)).elim
    · exact (he.not_lt ((tfimThermal_temperature_ray hr hq hqP.le hratio).1 h)).elim

theorem tfimThermal_classical_ray (c K:ℝ) (h:tfimThermalCriticalCoupling 0=c) :
    (K=tfimThermalCriticalCoupling (0*K) ↔ K=c) := by simp [h]
end TFIMCKG
