module
public import TFIMCKG.DisorderedBGFromEqualTime
public import TFIMCKG.OrderedAnnulusSeamRateLimit

/-! Exact arbitrary-time two-spin registration for the true spatially
free finite (q=2) Poisson law at rates (2K,g) on the unit circle.
There is no infinite-volume or BG input in the finite marked identity. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Topology BigOperators Classical

theorem disorderedBG_halfOpenCell_tendsto {u : ℝ} (hu : u∈Set.Ico (0:ℝ) 1) :
    Tendsto (fun n : ℕ=>((halfOpenCircleCell n u).val:ℝ)*((n:ℝ)+1)⁻¹) atTop (𝓝 u) := by
  have hinv : Tendsto (fun n : ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _=>norm_nonneg _) (fun n=>?_) hinv
  have hn : (0:ℝ)<(n:ℝ)+1 := by positivity
  let v : ℝ := ((n:ℝ)+1)*u
  have hN := (fkTimeBin_bounds (Nat.succ_pos n) hu.1 hu.2).1
  have hcast : (((halfOpenCircleCell n u).val:ℕ):ℝ)=(⌊v⌋:ℤ) := by
    have hcast' : ((halfOpenCircleCell n u).val:ℤ)=⌊v⌋ := by
      unfold halfOpenCircleCell
      rw [dite_eq_left hu]
      change ((fkTimeBin (n+1) u).toNat:ℤ)=⌊v⌋
      rw [Int.toNat_of_nonneg hN]
      simp only [fkTimeBin,v,Nat.cast_succ]
    exact_mod_cast hcast'
  rw [hcast,Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have h := Int.lt_floor_add_one v
    have he : -1≤(⌊v⌋:ℤ)-v := by linarith
    have hh := mul_le_mul_of_nonneg_right he (inv_nonneg.mpr hn.le)
    have hv : v*((n:ℝ)+1)⁻¹=u := by dsimp [v]; field_simp
    simpa only [sub_mul,neg_one_mul,hv] using hh
  · have hh := mul_le_mul_of_nonneg_right (Int.floor_le v) (inv_nonneg.mpr hn.le)
    have hv : v*((n:ℝ)+1)⁻¹=u := by dsimp [v]; field_simp
    rw [hv] at hh
    exact (sub_nonpos.mpr hh).trans (inv_nonneg.mpr hn.le)

def disorderedBGFiniteMarkedPoisson (L : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0≤g)
    (x y : Site L) (u : ℝ) : ℝ :=
  letI : MeasurableSpace (SpinSpatialBond L .free ⊕ Site L) := ⊤
  letI : MeasurableSingletonClass (SpinSpatialBond L .free ⊕ Site L) := ⟨fun _=>trivial⟩
  commonPoissonFKMean (graphPoissonPhysicalLaw (V:=Site L) (E:=SpinSpatialBond L .free)
    (fun _=>K) (fun _=>hK) g hg)
    (circleGraphMarkedClusters (@spinSpatialSrc L .free) (@spinSpatialDst L .free) {0,u})
    (fun w=>if circleGraphMarkedConnected (@spinSpatialSrc L .free) (@spinSpatialDst L .free)
      {0,u} x y 0 u (by simp) (by simp) w then 1 else 0)

set_option linter.style.haveILetI false in
theorem disorderedBGFiniteMarkedPoisson_eq_trace (L : ℕ) (K g : ℝ)
    (hK : 0≤K) (hg : 0<g) (x y : Site L) {u : ℝ} (hu : u∈Set.Ico (0:ℝ) 1) :
    disorderedBGFiniteMarkedPoisson L K g hK hg.le x y u=
      tfimCriticalTraceCorrelation L .free K g x y u := by
  letI : Nonempty (Site L) := ⟨x⟩
  letI : MeasurableSpace (SpinSpatialBond L .free ⊕ Site L) := ⊤
  letI : MeasurableSingletonClass (SpinSpatialBond L .free ⊕ Site L) := ⟨fun _=>trivial⟩
  let Q : Finset ℝ := {0,u}
  let a : CircleGraphQuery (Site L) Q := (x,⟨0,by simp [Q]⟩)
  let b : CircleGraphQuery (Site L) Q := (y,⟨u,by simp [Q]⟩)
  let F (C : CircleGraphQuery (Site L) Q → CircleGraphQuery (Site L) Q → Bool) : ℝ :=
    if C a b then 1 else 0
  have hF (C) : |F C|≤1 := by unfold F; split <;> norm_num
  have hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1 := by
    intro q h
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · simp
    · exact hu
  have h := graphMesh_fk_tendsto_physical_circle (@spinSpatialSrc L .free) (@spinSpatialDst L .free)
    (fun _=>K) (fun _=>hK) g hg Q hQ F hF
  have hLim : commonPoissonFKMean (graphPoissonPhysicalLaw (V:=Site L) (E:=SpinSpatialBond L .free)
      (fun _=>K) (fun _=>hK) g hg.le)
      (circleGraphMarkedClusters (@spinSpatialSrc L .free) (@spinSpatialDst L .free) Q)
      (fun w=>F (markedCircleQueries (@spinSpatialSrc L .free) (@spinSpatialDst L .free) Q w))=
      disorderedBGFiniteMarkedPoisson L K g hK hg.le x y u := by
    unfold disorderedBGFiniteMarkedPoisson
    congr 1
    funext w
    simp [F,a,b,Q,markedCircleQueries]
  rw [hLim] at h
  have ht := disorderedBG_fk_mesh_marked_tendsto L .free K g hg x y u
    (fun n=>halfOpenCircleCell n u) (disorderedBG_halfOpenCell_tendsto hu)
  apply tendsto_nhds_unique _ ht
  apply h.congr
  intro n
  have hS : graphFKSrc (M:=n) (@spinSpatialSrc L .free)=fkTrotterSrc := by
    funext e; rcases e with ⟨e,t⟩|⟨z,t⟩ <;> rfl
  have hD : graphFKDst (M:=n) (@spinSpatialDst L .free)=fkTrotterDst := by
    funext e; rcases e with ⟨e,t⟩|⟨z,t⟩ <;> rfl
  have hJ : graphFKCoupling (V:=Site L) (E:=SpinSpatialBond L .free) n (fun _=>K) g=
      fkTrotterCoupling K g := by
    funext e; rcases e with ⟨e,t⟩|⟨z,t⟩ <;> rfl
  simp only [fkCriticalMeshCorrelation,F,a,b,meshCircleQueries,orderedHalfOpenCircleCell_zero,
    hS,hD,hJ,decide_eq_true_eq]

end TFIMCKG
