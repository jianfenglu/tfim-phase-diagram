module
public import TFIMCKG.OrderedFKRectFaceNormalized

/-! Pass the exposed-face estimate to the normalized physical Poisson
FK law at fixed volume. The spatial upper-region no-contact probability
is left explicit. No cutoff-dependent geometry estimate is hidden. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology

/-- Explicit continuum exposed-face failure bound. The mesh choice
`k M` is only a Riemann scale and can be any integer sequence with
physical limit `η` and eventually admissible windows. -/
theorem orderedFKRectFace_noArm_continuum {n h d : ℕ}
    [MeasurableSpace (OrderedRectBond n h ⊕ OrderedRectSite n h)]
    [MeasurableSingletonClass (OrderedRectBond n h ⊕ OrderedRectSite n h)]
    (hd : d ≤ h) (hPos : 0 < d) (U : Finset (Fin (n+1))) (T : Finset (OrderedRectSite n h))
    (m r j : ℕ) (hmr : m+r ≤ j) (hj : j ≤ U.card)
    (J : OrderedRectBond n h → ℝ) (g K B η : ℝ)
    (hg : 0 < g) (hK : 0 ≤ K) (hJ : ∀ e, K ≤ J e)
    (hB : ∀ x, ∑ e ∈ Finset.univ.filter (fun e => orderedRectBondSrc e = x ∨ orderedRectBondDst e = x), J e ≤ B)
    (hDisj : Disjoint (U.map (orderedRectFaceEmbed hd)) T)
    (k : ℕ → ℕ) (hk : ∀ᶠ M : ℕ in atTop, 2*k M ≤ M)
    (hη : Tendsto (fun M : ℕ => ((k M:ℕ):ℝ)/((M:ℝ)+1)) atTop (𝓝 η)) :
    let s := @orderedRectBondSrc n h
    let t := @orderedRectBondDst n h
    let hJ₀ e := hK.trans (hJ e)
    let p := Real.exp (-2*g*(d:ℝ)) * (1-Real.exp (-(K*η))) * (1-Real.exp (-K))^(d-1)
    let q := 4*g^2*(2*η)
    orderedCircleFaceArmFailure s t J hJ₀ g hg.le (· ∈ orderedRectBottomSources U) (· ∈ T) ≤
      (U.card.choose j:ℝ) * Real.exp (2*B*(j:ℝ)) *
        orderedPlainContinuumNoCross s t J g (orderedRectFaceOldMask n h d)
          (· ∈ U.map (orderedRectFaceEmbed hd)) (· ∈ T) hJ₀ hg.le +
      ((U.card.choose r:ℝ)*q^r+(1-p)^m) := by
  classical
  dsimp only
  let s := @orderedRectBondSrc n h
  let t := @orderedRectBondDst n h
  let X := U.map (orderedRectFaceEmbed hd)
  let hJ₀ (e : OrderedRectBond n h) := hK.trans (hJ e)
  let A (M : ℕ) := orderedMeshFaceArmFailure s t J g (· ∈ orderedRectBottomSources U) (· ∈ T) M
  let C (M : ℕ) := orderedPlainMeshNoCross M s t J g (orderedRectFaceOldMask n h d) (· ∈ X) (· ∈ T)
  let c := (U.card.choose j:ℝ) * Real.exp (2*B*(j:ℝ))
  let p (x : ℝ) := Real.exp (-2*g*(d:ℝ)) * (1-Real.exp (-(K*x))) * (1-Real.exp (-K))^(d-1)
  let q (x : ℝ) := 4*g^2*(2*x)
  let uf (M : ℕ) : ℝ := (((k M:ℕ):ℝ)+1)/((M:ℝ)+1)
  let yf (M : ℕ) : ℝ := ((k M:ℕ):ℝ)/((M:ℝ)+1)
  let R (M : ℕ) := c*C M + ((U.card.choose r:ℝ)*q (yf M)^r+(1-p (uf M))^m)
  have hA := orderedMeshFaceArmFailure_tendsto s t J hJ₀ g hg (· ∈ orderedRectBottomSources U) (· ∈ T)
  have hC := orderedPlainMeshNoCross_tendsto s t J g (orderedRectFaceOldMask n h d) (· ∈ X) (· ∈ T) hJ₀ hg
  have hu : Tendsto uf atTop (𝓝 η) := by
    have h0 : Tendsto (fun M : ℕ => 1/((M:ℝ)+1)) atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [uf,add_div,add_zero] using hη.add h0
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hpLim := ((hp.tendsto η).comp hu).const_sub 1 |>.pow m
  have hqLim := ((hq.tendsto η).comp hη).pow r |>.const_mul (U.card.choose r:ℝ)
  have hR := (hC.const_mul c).add (hqLim.add hpLim)
  have hI : ∀ᶠ M in atTop, A M ≤ R M := by
    filter_upwards [hk] with M hM
    have h := orderedFKRectFace_noArm_normalized hd hPos U T (k M) hM m r j hmr hj J g K B hg hK hJ hB hDisj
    have hEq : ((↑(2*k M):ℝ) / ((M:ℝ)+1)) = 2*yf M := by
      rw [Nat.cast_mul]
      simp [yf,mul_div_assoc]
    dsimp only at h
    rw [hEq] at h
    exact h
  exact le_of_tendsto_of_tendsto hA hR hI

end TFIMCKG
