module
public import TFIMCKG.OrderedFKAmbientWiredShellMonotone
public import TFIMCKG.OrderedFKWindowPointColumnWiredLimit

/-! The BG wire-limit probability of reaching one fixed physical halo
is no greater than the actual moving-wall finite probability at that
halo. This is a consequence of FKG on its retained physical tags and
a fixed-window approximation, not an assumed coupling of volumes. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology BigOperators
set_option warn.classDefReducibility false

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

def orderedFKAmbientHaloRetainedGridIndex (r n : ℕ) :
    OrderedCenteredHaloMeshKept r (orderedFKDyadicMeshSize n)→
      OrderedFKDyadicIndex (OrderedHaloPhysicalRetainedTag r)
  | .inl (.inl (e,j))=>(.inl (.inl e),n,j.val)
  | .inl (.inr (x,j))=>(.inr x,n,j.val)
  | .inr (e,j)=>(.inl (.inr e),n,j.val)

def orderedFKAmbientHaloFixedHitGrid (r n : ℕ) (x : Site (2*r+1)) (t : ℝ) : Set OrderedFKAmbientDyadicCode :=
  orderedFKWindowPointColumnGrid orderedRectBondSrc orderedRectBondDst
    (orderedCenteredHaloPinned r (r+1)) (orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl x))
    t (orderedFKCenteredTag (r+1)) n

def orderedFKAmbientHaloFixedHit (r : ℕ) (x : Site (2*r+1)) (t : ℝ) : Set OrderedFKAmbientDyadicCode :=
  orderedFKWindowPointColumnEvent orderedRectBondSrc orderedRectBondDst
    (orderedCenteredHaloPinned r (r+1)) (orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl x))
    t (orderedFKCenteredTag (r+1))

theorem orderedFKAmbientHaloFixedHitGrid_shell_mono {r m : ℕ} (hrm : r≤m)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (n : ℕ) (x : Site (2*r+1)) (t : ℝ) :
    (orderedFKAmbientWiredShellDyadicLaw m K hK g hg).real (orderedFKAmbientHaloFixedHitGrid r n x t)≤
      (orderedFKAmbientWiredShellDyadicLaw r K hK g hg).real (orderedFKAmbientHaloFixedHitGrid r n x t) := by
  let M := orderedFKDyadicMeshSize n
  let u := ghostTrotterSrc (n:=M) orderedRectBondSrc (criticalExitInner r)
  let v := ghostTrotterDst (n:=M) (H:=CriticalSquareExit r) (V:=Site (2*r+1)) orderedRectBondDst
  let z : GhostTrotterVertex (Site (2*r+1)) M := .inl (x,halfOpenCircleCell M t)
  let F (a : OrderedCenteredHaloMeshKept r M→Bool) : ℝ := if fkIntrinsicConnected u v a z (.inr ()) then 1 else 0
  have hF (a) : |F a|≤1 := by unfold F; split <;> norm_num
  have h0 (a) : 0≤F a := by unfold F; split <;> norm_num
  have hm : Monotone F := by
    intro a b hab
    unfold F
    by_cases ha : fkIntrinsicConnected u v a z (.inr ())
    · simp [ha,fkIntrinsicConnected_mono hab ha]
    · simp only [ha,ite_false]; split <;> norm_num
  let q := orderedFKAmbientHaloRetainedGridIndex r n
  have h := orderedFKAmbientWiredShell_retainedTest_le hrm K g hK hg q F hF h0 hm
  let A := orderedFKAmbientHaloFixedHitGrid r n x t
  have hA : MeasurableSet A := orderedFKWindowPointColumnGrid_measurable _ _ _ _ _ _ _
  have he (C : OrderedFKAmbientDyadicCode) : F (fun i=>C (orderedHaloAmbientDyadicRetainedIndex r (q i))) =
      A.indicator (1 : OrderedFKAmbientDyadicCode→ℝ) C := by
    have heq : (fun i=>C (orderedHaloAmbientDyadicRetainedIndex r (q i))) =
        orderedFKAmbientHaloGhostBits r n C := by
      funext i
      rcases i with (⟨e,j⟩|⟨y,j⟩)|⟨e,j⟩ <;> rfl
    have hc : C∈A ↔ fkIntrinsicConnected u v (orderedFKAmbientHaloGhostBits r n C) z (.inr ()) :=
      orderedFKAmbientHaloMesh_hit_iff_fixedGhost (Nat.lt_succ_self r) n C x t
    rw [heq]
    unfold F
    by_cases hC : C∈A
    · simp [Set.indicator,hC,hc.mp hC]
    · simp [Set.indicator,hC,mt hc.mpr hC]
  have hefun : (fun C=>F (fun i=>C (orderedHaloAmbientDyadicRetainedIndex r (q i)))) =
      A.indicator (1 : OrderedFKAmbientDyadicCode→ℝ) := funext he
  rw [hefun,integral_indicator_one hA,integral_indicator_one hA] at h
  exact h

theorem orderedFKAmbientHaloFixedHitGrid_limit_le
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (ν : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK g hg ν)
    (r n : ℕ) (x : Site (2*r+1)) (t : ℝ) :
    (ν : Measure OrderedFKAmbientDyadicCode).real (orderedFKAmbientHaloFixedHitGrid r n x t)≤
      (orderedFKAmbientWiredShellDyadicLaw r K hK g hg).real (orderedFKAmbientHaloFixedHitGrid r n x t) := by
  have hA := orderedFKWindowPointColumnGrid_measurable orderedRectBondSrc orderedRectBondDst
    (orderedCenteredHaloPinned r (r+1)) (orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl x))
    t (orderedFKCenteredTag (r+1)) n
  have hF := orderedFKWindowPointColumnGrid_finite orderedRectBondSrc orderedRectBondDst
    (orderedCenteredHaloPinned r (r+1)) (orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl x))
    t (orderedFKCenteredTag (r+1)) n
  have h := orderedMultitimeCylinder_finiteObservable_tendsto _ _ hBG.physicalCylinderLimit _ hF
  simp_rw [integral_indicator_one hA] at h
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop r] with m hm
  exact orderedFKAmbientHaloFixedHitGrid_shell_mono hm K g hK hg n x t


/-- Actual fixed-wall lower bound for the corresponding moving finite
wall probability. The physical event is already registered with the
native marked Poisson law, including all times on the target rods. -/
theorem ordered_BG_fixedHit_le_wiredShell_hit
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (ν : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK g hg ν)
    (r : ℕ) (x : Site (2*r+1)) (t : ℝ) (ht : t∈Set.Ico (0:ℝ) 1) :
    (ν : Measure OrderedFKAmbientDyadicCode).real (orderedFKAmbientHaloFixedHit r x t)≤
      (orderedFKAmbientWiredShellDyadicLaw r K hK g hg).real (orderedFKAmbientHaloFixedHit r x t) := by
  let μ := orderedFKAmbientWiredShellDyadicLaw r K hK g hg
  let _ : IsProbabilityMeasure μ := orderedFKAmbientWiredShellDyadicLaw_isProbability r K hK g hg
  let R := r+1
  let P := orderedCenteredHaloPinned r R
  let w := orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl x)
  let f := orderedFKCenteredTag R
  let Q : Finset ℝ := {t}
  let a : CircleGraphQuery (Site (2*R+1)) Q := (w,⟨t,by simp [Q]⟩)
  let A := orderedFKAmbientHaloFixedHit r x t
  let rates := orderedFKAmbientDyadicNNRate K g hK hg.le
  let c := (orderedFKWindowBadMeshConstant rates (orderedFKWindowTagSet f) (Q.card+2)).toReal
  have hQ (u : ℝ) (hu : u∈Q) : u∈Set.Ico (0:ℝ) 1 := by
    have he : u=t := by simpa [Q] using hu
    rwa [he]
  have hf (u : OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)) :
      orderedFKAmbientIsDeath (f u)=orderedFKTagIsDeath u := by cases u <;> rfl
  obtain ⟨N,hN⟩ := eventually_atTop.mp (orderedFKWindowQueryCells_query_separated_eventually Q hQ)
  have hLim : Tendsto (fun n : ℕ=>c*((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun n : ℕ=>((2:ℝ)⁻¹)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [inv_pow] using h₀.const_mul c
  change (ν : Measure OrderedFKAmbientDyadicCode).real A≤μ.real A
  by_contra! h
  have hε : 0<((ν : Measure OrderedFKAmbientDyadicCode).real A-μ.real A)/3 := by linarith
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and ((tendsto_order.mp hLim).2 _ hε)).exists
  obtain ⟨hS,hL⟩ := hN n hn
  have hBig := orderedFKWindowPointColumn_code_probability_error orderedRectBondSrc orderedRectBondDst
    P Q hQ a f hf ν rates
    (orderedFKAmbientWiredShellDyadic_limit_firstTwoMoments K g hK hg ν hBG.physicalCylinderLimit)
    (ordered_BG_wiredAmbientSimpleDecoded K g hK hg ν hBG) n hS hL
  have hSmall := orderedFKWindowPointColumn_code_probability_error orderedRectBondSrc orderedRectBondDst
    P Q hQ a f hf μ rates
    (orderedFKAmbientWiredShellDyadic_finite_firstTwoMoments r K g hK hg)
    (orderedFKAmbientWiredShellFiniteSimpleDecoded_ae r K g hK hg) n hS hL
  let D := orderedFKAmbientHaloFixedHitGrid r n x t
  change |(ν : Measure OrderedFKAmbientDyadicCode).real A-
    (ν : Measure OrderedFKAmbientDyadicCode).real D|≤c*((2:ℝ)^n)⁻¹ at hBig
  change |μ.real A-μ.real D|≤c*((2:ℝ)^n)⁻¹ at hSmall
  have hm : (ν : Measure OrderedFKAmbientDyadicCode).real D≤μ.real D :=
    orderedFKAmbientHaloFixedHitGrid_limit_le K g hK hg ν hBG r n x t
  linarith only [(abs_le.mp hBig).2,(abs_le.mp hSmall).1,hm,he,h]

end TFIMCKG
