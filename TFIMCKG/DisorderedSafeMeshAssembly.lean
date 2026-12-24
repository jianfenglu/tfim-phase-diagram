module
public import TFIMCKG.DisorderedPhysicalSafeResponses
public import TFIMCKG.DisorderedPhysicalMeshStop
public import TFIMCKG.DisorderedObservationQuantumLimit
/-! Glue the canonical guarded step, the physical terminal bounds,
and the exact marked Trotter limit. The finite-volume comparison input
is explicitly singled out from the geometric safe-radius premises. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator Topology

variable {N : ℕ}

set_option maxHeartbeats 800000 in
theorem disorderedPhysicalLPPL_of_safeComparison
    (bnd : Boundary) (U : Finset (Site N)) (P : Finset U) (Aplus : Finset P)
    (hNoAC : ∀ e∈disorderedTouchedBonds bnd (disorderedObservationSites U P),e⊆U)
    (hAplus : ∀ e∈disorderedTouchedBonds bnd (disorderedObservationSites U P),
      ∀ y : P,y.1.1∈e → y∈Aplus)
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (V₁ V₂ : SpinCutMatrix (SpinOutside U)) (hv₁ : V₁.IsHermitian) (hv₂ : V₂.IsHermitian)
    (h₁ : (hamiltonian N bnd K g+spinEmbedExterior U V₁).IsHermitian)
    (h₂ : (hamiltonian N bnd K g+spinEmbedExterior U V₂).IsHermitian)
    (dist : Site N→Site N→ℕ) (a₀ : U) (L r r₀ b m : ℕ) (hb : 0<b) (hm : 0<m)
    (hDiag : ∀ x : U,dist x.1 x.1=0)
    (hNbr : ∀ x : U,∀ e∈bonds N bnd,∀ u∈e,∀ v∈e,dist x.1 v≤dist x.1 u+1)
    (hTriangle : ∀ x y z,dist x z≤dist x y+dist y z)
    (hSafe : ∀ x : U,dist a₀.1 x.1+(L+1)≤r/3→∀ z,dist x.1 z≤L+1→z∈U)
    (hCollar : ∀ x : U,(disorderedLocalCollar U dist x L).card≤b)
    (hRoot : ∀ x∈Aplus.image Subtype.val,dist a₀.1 x.1≤r₀)
    (hRadius : 12*r₀≤r)
    (W Wplus : Finset U) (hW : ∀ x : U,dist a₀.1 x.1≤r/3→x∈W)
    (hSep : ∀ e∈disorderedTouchedBonds bnd (W.image Subtype.val),e⊆U)
    (hWplus : ∀ e∈disorderedTouchedBonds bnd (W.image Subtype.val),∀ y : U,
      y.1∈e → y∉W → y∈Wplus)
    (d : ℝ) (hd : 0≤d) (hCard : (Wplus.card:ℝ)≤d*(r:ℝ))
    (p t z ε : ℝ) (hp : 0<p) (hp1 : p<1) (ht : 1≤t) (htz : t≤z)
    (hGate : t*((1-p)+p*z^b)≤z) (hε : 0≤ε)
    (hCmps : ∀ᶠ j : ℕ in atTop,∀ (T : Finset U) (x : U) (hx : x∉T)
      (ha : dist a₀.1 x.1+(L+1)≤r/3),
        DisorderedPhysicalSafeComparison bnd U dist L T x (hDiag x) hx (hNbr x) (hSafe x ha) K g p
          (m*(j+1)))
    (O : SpinCutMatrix (SpinOutside P)) (hO : ‖O‖≤1) :
    let ρ₁ := (gibbsDensity (hamiltonian N bnd K g+spinEmbedExterior U V₁) h₁).matrix
    let ρ₂ := (gibbsDensity (hamiltonian N bnd K g+spinEmbedExterior U V₂) h₂).matrix
    let C := 2*(K*((disorderedTouchedBonds bnd (disorderedObservationSites U P)).card:ℝ))+
      g*(Fintype.card (SpinOutside P):ℝ)
    let k := (Aplus.image Subtype.val).card
    let n := r/(4*(L+1))
    let v := 2*Real.log (Real.cosh g)
    ‖(disorderedNestedObservation U P O*(ρ₁-ρ₂)).trace‖ ≤
      2*Real.exp C*((k:ℝ)*(p*(b:ℝ))^(n/2)*(1+Real.exp (v*ε*(n:ℝ))) +
      z^k*Real.exp (-(ε*Real.log t)*(n:ℝ)*((n/2:ℕ):ℝ))*(1+Real.exp (v*d*(r:ℝ)))) := by
  intro ρ₁ ρ₂ C k n v
  let allowed (x : U) := dist a₀.1 x.1+(L+1)≤r/3
  let D := fun x=>disorderedLocalCollar U dist x L
  apply disorderedObservation_quantum_of_mesh bnd U P Aplus hNoAC hAplus K g hK hg.le
    V₁ V₂ h₁ h₂ m hm _ _ O hO
  have hZ₁ := (disorderedMesh_divisible_tendsto m hm).eventually
    (disorderedPhysicalTraceMesh_eventually_nonzero bnd U K g V₁ h₁)
  have hZ₂ := (disorderedMesh_divisible_tendsto m hm).eventually
    (disorderedPhysicalTraceMesh_eventually_nonzero bnd U K g V₂ h₂)
  filter_upwards [hCmps,hZ₁,hZ₂] with j hj hz₁ hz₂
  let M := m*(j+1)-1
  have hSize : M+1=m*(j+1) := by
    dsimp only [M]
    have hpos : 0<m*(j+1) := Nat.mul_pos hm (Nat.succ_pos j)
    omega
  have hResp : DisorderedGuardedLocalResponse
      (disorderedPhysicalPathFunctional bnd U K g V₁ M-disorderedPhysicalPathFunctional bnd U K g V₂ M)
      D p allowed := by
    apply disorderedPhysicalSafeResponse bnd U dist L allowed hDiag hNbr hSafe K g p hg hp hp1 V₁ V₂
    intro T x hx ha
    rw [hSize]
    exact hj T x hx ha
  have hMove (x y : U) (hy : y∈D x) : dist a₀.1 y.1≤dist a₀.1 x.1+(L+1) := by
    have hD := (disorderedLocalCollar_mem U dist x y L).1 hy
    exact (hTriangle a₀.1 x.1 y.1).trans_eq (by rw [hD])
  dsimp only
  intro f hfS hfB
  exact disorderedPhysicalMeshStop_bill (M:=M) bnd U K g hg.le V₁ V₂ hv₁ hv₂ hz₁ hz₂
    D L r r₀ b hb hCollar (fun x=>dist a₀.1 x.1) W Wplus hMove hW hSep hWplus
    hRadius d hd hCard (Aplus.image Subtype.val) hRoot f hfB hfS p t z ε hp.le hp1.le ht htz hGate hε hResp

end TFIMCKG
