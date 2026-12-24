module
public import TFIMCKG.EntropyFlowProductTesters
public import TFIMCKG.EntropyFlowExactTrajectory
public import TFIMCKG.EntropyTransport
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The unrescaled qubit product entropy bound enters only at time zero.
Separate from the CKG comparison, the physical V-frame preserves the exact
unitless excitation number and integration adds the entropy derivative bill. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

theorem entropyFlowProductNumber_eq_pullback {L : ℕ} (V : EntropyFlowSpinOp L)
    (hV : star V*V=1 ∧ V*star V=1) (Y : SpinCutMatrix (Site L)) :
    let W := (entropyFlowProductFrame L).trans (entropyFlowUnitaryIsometry V hV)
    let Y₀ := (gaussianVectorizeEquiv (SpinConfig (Site L))).symm
      (star V (gaussianVectorizeEquiv _ Y))
    excitationTransportedNumber W Y=excitationTransportedNumber (entropyFlowProductFrame L) Y₀ := by
  intro W Y₀
  let e := gaussianVectorizeEquiv (SpinConfig (Site L))
  have he : e Y₀=star V (e Y) := e.apply_symm_apply _
  unfold excitationTransportedNumber
  rw [he]
  rfl

theorem entropyFlow_integrate_clamped_derivative (F F' : ℝ→ℝ) (C N : ℝ)
    (hD : ∀ t∈Icc (0:ℝ) 1,HasDerivWithinAt F (F' t) (Icc 0 1) t)
    (hUp : ∀ t∈Icc (0:ℝ) 1,F' t≤C*N) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    F t≤F 0+t*C*N := by
  let G := fun x => F x-x*(C*N)
  have hG (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
      HasDerivWithinAt G (F' x-C*N) (Icc 0 1) x := by
    have hLin : HasDerivAt (fun u : ℝ=>u*(C*N)) (C*N) x := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id x).mul_const (C*N)
    exact (hD x hx).sub hLin.hasDerivWithinAt
  have hAnti : AntitoneOn G (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx=>(hG x hx).continuousWithinAt) (f':=fun x=>F' x-C*N)
    · intro x hx
      exact (hG x (interior_subset hx)).mono interior_subset
    · intro x hx
      exact sub_nonpos.mpr (hUp x (interior_subset hx))
  have h := hAnti (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩) ht ht.1
  change F t-t*(C*N)≤F 0-0*(C*N) at h
  linarith only [h]

/-- The pre-transport theorem is exactly the maximally mixed qubit Gross
bound, in normalized Hilbert--Schmidt convention. No Gaussian rate or
local-CGK constant is absorbed into it. -/
def EntropyFlowProductGrossBound (C : ℝ) : Prop :=
  ∀ (L : ℕ) (b : Boundary) (Y : SpinCutMatrix (Site L)),Y.IsHermitian →
    ‖gaussianVectorizeEquiv _ Y‖=1 →
    squaredTransportEntropy Y (gibbsSqrt (hamiltonian L b 0 0) (hamiltonian_isHermitian L b 0 0))≤
      C*excitationTransportedNumber (entropyFlowProductFrame L) Y

theorem entropyFlow_integrate_product_anchor {L : ℕ}
    (b : Boundary) (Cp Ce : ℝ) (hProd : EntropyFlowProductGrossBound Cp)
    (Y Ω : ℝ→SpinCutMatrix (Site L))
    (hY0 : (Y 0).IsHermitian) (hYn : ‖gaussianVectorizeEquiv _ (Y 0)‖=1)
    (hΩ0 : Ω 0=gibbsSqrt (hamiltonian L b 0 0) (hamiltonian_isHermitian L b 0 0))
    (δ : ℝ→ℝ)
    (hD : ∀ t∈Icc (0:ℝ) 1,HasDerivWithinAt (fun u=>squaredTransportEntropy (Y u) (Ω u))
        (δ t) (Icc 0 1) t)
    (hUp : ∀ t∈Icc (0:ℝ) 1,δ t≤Ce*excitationTransportedNumber (entropyFlowProductFrame L) (Y 0))
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    squaredTransportEntropy (Y t) (Ω t)≤(Cp+t*Ce)*
      excitationTransportedNumber (entropyFlowProductFrame L) (Y 0) := by
  have h := entropyFlow_integrate_clamped_derivative
    (fun u=>squaredTransportEntropy (Y u) (Ω u)) δ Ce _ hD hUp t ht
  have h0 := hProd L b (Y 0) hY0 hYn
  rw [hΩ0] at h
  exact (h.trans (add_le_add h0 le_rfl)).trans_eq (by ring)

end TFIMCKG
