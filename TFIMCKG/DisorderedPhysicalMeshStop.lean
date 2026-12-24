module
public import TFIMCKG.DisorderedInitialRoster
public import TFIMCKG.DisorderedPhysicalCollarVariation
/-! The guarded sweep applied to the original physical mesh, with both
terminal variation bounds supplied by the exact physical trace measure.
The two nonnegative variation terms may be paid symmetrically, without
assuming that either arbitrary-strength complex exterior is positive. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators Matrix

variable {N M : ℕ}
local notation "X" => (Fin (M+1)→Bool)

private theorem disorderedVariation_symmetric (g : ℝ) (s : ℕ) :
    2*Real.cosh g^s ≤ 1+Real.exp ((2*Real.log (Real.cosh g))*(s:ℝ)) := by
  rw [show (2*Real.log (Real.cosh g))*(s:ℝ)=(s:ℝ)*Real.log (Real.cosh g)+
      (s:ℝ)*Real.log (Real.cosh g) by ring,Real.exp_add,Real.exp_nat_mul,Real.exp_log (Real.cosh_pos g)]
  nlinarith only [sq_nonneg (Real.cosh g^s-1)]

private theorem disorderedVariation_of_collar_card (g : ℝ) (s r : ℕ) (d : ℝ)
    (hD : (s:ℝ)≤d*(r:ℝ)) :
    2*Real.cosh g^s ≤ 1+Real.exp ((2*Real.log (Real.cosh g)*d)*(r:ℝ)) := by
  apply (disorderedVariation_symmetric g s).trans
  apply add_le_add_right
  apply Real.exp_le_exp.mpr
  rw [mul_assoc (2*Real.log (Real.cosh g)) d (r:ℝ)]
  exact mul_le_mul_of_nonneg_left hD (mul_nonneg (by norm_num : (0:ℝ)≤2) (Real.log_nonneg (Real.one_le_cosh g)))

set_option maxHeartbeats 500000 in
theorem disorderedPhysicalMeshStop_bill
    (bnd : Boundary) (U : Finset (Site N)) (K g : ℝ) (hg : 0≤g)
    (V₁ V₂ : SpinCutMatrix (SpinOutside U)) (hv₁ : V₁.IsHermitian) (hv₂ : V₂.IsHermitian)
    (hZ₁ : disorderedPhysicalTraceMesh bnd U K g V₁ M≠0)
    (hZ₂ : disorderedPhysicalTraceMesh bnd U K g V₂ M≠0)
    (D : U→Finset U) (L r r₀ b : ℕ) (hb : 0<b) (hD : ∀ x,(D x).card≤b)
    (dist₀ : U→ℕ) (W Wplus : Finset U)
    (hDist : ∀ x y,y∈D x → dist₀ y≤dist₀ x+(L+1))
    (hW : ∀ x,dist₀ x≤r/3→x∈W)
    (hSep : ∀ e∈disorderedTouchedBonds bnd (W.image Subtype.val),e⊆U)
    (hWplus : ∀ e∈disorderedTouchedBonds bnd (W.image Subtype.val),∀ y : U,
      y.1∈e → y∉W → y∈Wplus)
    (hRadius : 12*r₀≤r)
    (d : ℝ) (_hd : 0≤d) (hCard : (Wplus.card:ℝ)≤d*(r:ℝ))
    (S : Finset U) (hRoot : ∀ x∈S,dist₀ x≤r₀)
    (f : (U→X)→ℝ) (hf : ∀ u,|f u|≤1) (hs : disorderedSupported S f)
    (p t z ε : ℝ) (hp : 0≤p) (hp1 : p≤1) (ht : 1≤t) (htz : t≤z)
    (hGate : t*((1-p)+p*z^b)≤z) (hε : 0≤ε) :
    let Λ := disorderedPhysicalPathFunctional bnd U K g V₁ M-disorderedPhysicalPathFunctional bnd U K g V₂ M
    DisorderedGuardedLocalResponse Λ D p (fun x=>dist₀ x+(L+1)≤r/3) →
    let n := r/(4*(L+1))
    let v := 2*Real.log (Real.cosh g)
    ‖Λ f‖ ≤
      (S.card:ℝ)*(p*(b:ℝ))^(n/2)*(1+Real.exp (v*ε*(n:ℝ))) +
      z^S.card*Real.exp (-(ε*Real.log t)*(n:ℝ)*((n/2:ℕ):ℝ))*(1+Real.exp (v*d*(r:ℝ))) := by
  intro Λ hLocal n v
  let μ := disorderedPhysicalPathFunctional bnd U K g V₁ M
  let ν := disorderedPhysicalPathFunctional bnd U K g V₂ M
  have hConst (a : ℝ) : Λ (fun _=>a)=0 := by
    change μ (fun _=>a)-ν (fun _=>a)=0
    rw [disorderedPhysicalPathFunctional_const _ _ _ _ _ hZ₁,
      disorderedPhysicalPathFunctional_const _ _ _ _ _ hZ₂,sub_self]
  have hv : 0≤v := mul_nonneg (by norm_num) (Real.log_nonneg (Real.one_le_cosh g))
  by_cases hZero : S=∅
  · let u : U→X := fun _ _=>false
    have hEq : f=(fun _=>f u) := funext (fun w=>disorderedSupport_empty_const (hZero ▸ hs) w u)
    rw [hEq,hConst,norm_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
      (mul_nonneg hp (Nat.cast_nonneg _)) _)) (add_nonneg zero_le_one (Real.exp_pos _).le))
      (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (ht.trans htz)) _)
        (Real.exp_pos _).le) (add_nonneg zero_le_one (Real.exp_pos _).le))
  · have hk : 0<S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hZero)
    obtain ⟨e,hOrder⟩ := disorderedBreadthFirstOrder
      (fun a : DisorderedForestAddress b n S.card=>disorderedGWAddressDepth b n a.2)
    have hSmall (P : Finset U) (F : (U→X)→ℝ) (hS : disorderedSupported P F) (hF : ∀ u,|F u|≤1) :
        ‖Λ F‖≤1+Real.exp (v*(P.card:ℝ)) := by
      change ‖μ F-ν F‖≤_
      calc
        _ ≤ ‖μ F‖+‖ν F‖ := norm_sub_le _ _
        _ ≤ 2*Real.cosh g^P.card := by
          rw [two_mul]
          exact add_le_add
            (disorderedPhysicalPathFunctional_variation bnd U P K g hg V₁ hv₁ F hF hS)
            (disorderedPhysicalPathFunctional_variation bnd U P K g hg V₂ hv₂ F hF hS)
        _ ≤ _ := disorderedVariation_symmetric g P.card
    have hLarge (F : (U→X)→ℝ) (hS : disorderedSupported W F) (hF : ∀ u,|F u|≤1) :
        ‖Λ F‖≤1+Real.exp (v*d*(r:ℝ)) := by
      change ‖μ F-ν F‖≤_
      calc
        _ ≤ ‖μ F‖+‖ν F‖ := norm_sub_le _ _
        _ ≤ 2*Real.cosh g^Wplus.card := by
          rw [two_mul]
          exact add_le_add
            (disorderedPhysicalPathFunctional_collar_variation bnd U W Wplus hSep hWplus K g hg V₁ hv₁ F hF hS)
            (disorderedPhysicalPathFunctional_collar_variation bnd U W Wplus hSep hWplus K g hg V₂ hv₂ F hF hS)
        _ ≤ _ := disorderedVariation_of_collar_card g Wplus.card r d hCard
    exact disorderedGuardedStoppedSweep_bill Λ D p hb hk hD L r r₀ dist₀ W hLocal hDist hW
      hRadius rfl e hOrder (disorderedRootRoster S b n f hf hs)
      (disorderedRootRoster_initial S b n r₀ dist₀ hRoot f hf hs)
      v (v*d) ε t z hv hp hp1 ht htz hGate hε (fun _ _=>false) hConst hSmall hLarge

end TFIMCKG
