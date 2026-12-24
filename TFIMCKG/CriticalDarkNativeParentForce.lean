module
public import TFIMCKG.PhysicalSweepRayleigh
public import TFIMCKG.CriticalDissipativeTFIMTail

/-! The honest restricted parent action is paid by the already
proved magnetic single-site forcing in row-first coordinates.
The swap is an isometry, so it introduces no volume factor. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

private theorem criticalNativeParent_coordinate_act {L : ℕ}
    (T : TFIMCellOp L) (u : TFIMCellHilbert L) :
    orderedVectorSwap ((Matrix.toEuclideanCLM (𝕜:=ℂ)) (orderedParentCoordinateEquiv T) u)
      =T (orderedVectorSwap u) := by
  let M := (Matrix.toEuclideanCLM (𝕜:=ℂ)).symm T
  have h := orderedVectorSwap_act M u
  change orderedVectorSwap ((Matrix.toEuclideanCLM (𝕜:=ℂ)) (orderedParentCoordinateEquiv T) u)=
     (Matrix.toEuclideanCLM (𝕜:=ℂ)) M (orderedVectorSwap u) at h
  rw [show (Matrix.toEuclideanCLM (𝕜:=ℂ)) M=T from StarAlgEquiv.apply_symm_apply _ _] at h
  exact h

theorem criticalNativeParent_magnetic_force (K g : ℝ) :
    ∃ U a : ℝ,0≤U ∧ 0<a ∧ ∀ (L : ℕ) (b : Boundary) (x y : Site L),
      let Ω := tfimGaussianGibbsVector L b K g
      ‖tfimSiteParent L b K g x (physicalMagneticRead y Ω)‖≤
        U*Real.exp (-a*((tfimCutGraph L b).dist x y:ℝ)) := by
  obtain ⟨U,a,hU,ha,h⟩ := tfimSiteParent_magnetic_force K g
  refine ⟨U,a,hU,ha,?_⟩
  intro L b x y
  let Q := hamiltonian L b K g
  let hQ := hamiltonian_isHermitian L b K g
  let W := orderedGibbsVector Q hQ
  let Ω := tfimGaussianGibbsVector L b K g
  let T := tfimSiteParent L b K g x
  let Z := physicalMagneticRead y
  have hW : orderedVectorSwap W=Ω := orderedVectorSwap_gibbs _
  have hZ : orderedParentCoordinateEquiv Z=orderedMagneticSign y := by
    exact StarAlgEquiv.apply_symm_apply _ _
  have h₁ := criticalNativeParent_coordinate_act Z W
  rw [hZ,hW] at h₁
  have h₂ := criticalNativeParent_coordinate_act T ((Matrix.toEuclideanCLM (𝕜:=ℂ))
    (orderedMagneticSign y) W)
  rw [h₁] at h₂
  change ‖T (Z Ω)‖≤_
  rw [←h₂,orderedVectorSwap.norm_map]
  exact h L b x y

theorem criticalNativeParent_restricted_force (K g : ℝ) :
    ∃ U a : ℝ,0≤U ∧ 0<a ∧ ∀ (L : ℕ) (b : Boundary)
      (x y : Site L) (S : Finset (Site L))
      (hS : ∀z∈S, ((tfimCutGraph L b).dist y z:ℝ)≤
        ((tfimCutGraph L b).dist x y:ℝ)/3),
      let Ω := tfimGaussianGibbsVector L b K g
      let P := ∑ z∈S, tfimSiteParent L b K g z
      ‖P (physicalMagneticRead x Ω)‖≤
        U*Real.exp (-a*((tfimCutGraph L b).dist x y:ℝ)) := by
  obtain ⟨U,c,hU,hc,hForce⟩ := criticalNativeParent_magnetic_force K g
  obtain ⟨D,hD,hTail⟩ := criticalTFIMCenterTail_uniform c hc
  refine ⟨U*D,c/3,mul_nonneg hU hD,by linarith,?_⟩
  intro L b x y S hS Ω P
  let Y := physicalMagneticRead x Ω
  have hdist (z : Site L) (hz : z∈S) :
      (2/3:ℝ)*((tfimCutGraph L b).dist x y:ℝ)≤((tfimCutGraph L b).dist z x:ℝ) :=
    criticalTFIMCenterSplit_distances b x y z (hS z hz)
  change ‖(∑ z∈S,tfimSiteParent L b K g z) Y‖≤_
  rw [sum_apply]
  calc
    _ ≤ ∑ z∈S,‖tfimSiteParent L b K g z Y‖ := norm_sum_le _ _
    _ ≤ ∑ z∈S,U*Real.exp (-c*((tfimCutGraph L b).dist z x:ℝ)) :=
      Finset.sum_le_sum fun z _=>hForce L b z x
    _ = U*(∑ z∈S,Real.exp (-c*((tfimCutGraph L b).dist z x:ℝ))) := by rw [Finset.mul_sum]
    _ ≤ U*(D*Real.exp (-c/2*((2/3:ℝ)*((tfimCutGraph L b).dist x y:ℝ)))) :=
      mul_le_mul_of_nonneg_left (hTail L b x _ S hdist) hU
    _ = _ := by rw [show -c/2*((2/3:ℝ)*((tfimCutGraph L b).dist x y:ℝ))=
      -(c/3)*((tfimCutGraph L b).dist x y:ℝ) by ring]; ring

end TFIMCKG
