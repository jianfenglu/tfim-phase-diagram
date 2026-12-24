module
public import TFIMCKG.ExteriorLRCutShells
public import TFIMCKG.ExteriorLRReverseCLM

/-! Glue finite layers and both time orientations to a continuous skew
Gibbs transport path, with literal thermodynamic-volume-independent
constants. No additional spatial mixing estimate enters this step. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

def exteriorLRBothOrientations (L : ℕ) (b : Boundary) (U : ℝ→ExteriorLROp (Site L))
    (C₀ a : ℝ) : Prop :=
  ∀ (X : Finset (Site L)) (l : ℕ),0<l→
    ∀ (A : ExteriorLROp (Site L)),exteriorDoubledLocalCLM (X:Set (Site L)) A →
    ∀ t∈Icc (0:ℝ) 1, ∀ rev : Bool,
    let S := exteriorLRSpinNeighborhood b X l
    let D := if rev then U t*A*star (U t) else star (U t)*A*U t
    let V := exteriorLRPairedTwirl S D
    exteriorDoubledLocalCLM (S:Set (Site L)) V ∧
    ‖D-V‖≤C₀*(X.card:ℝ)*‖A‖*Real.exp (-a*Real.sqrt (Real.sqrt (l:ℝ)))

set_option maxHeartbeats 1600000 in
theorem exterior_tfim_lr_flow_of_common_cuts
    (m : ℕ) (C κ : ℝ) (hC : 0≤C) (hκ : 0<κ) :
    ∃ C₀ : ℝ,0≤C₀ ∧ ∀ (L : ℕ) (b : Boundary)
      {q : Type} [Fintype q] (i : q→Site L)
      (U : ℝ→ExteriorLROp (Site L))
      (Tx : q→ℝ→ExteriorLROp (Site L)) (V : q→ℕ→ℝ→ExteriorLROp (Site L)),
      (∀v,(Finset.univ.filter (fun x:q=>i x=v)).card≤m) →
      U 0=1 →
      (∀s∈Icc (0:ℝ) 1,HasDerivWithinAt U ((∑x,Tx x s)*U s) (Icc (0:ℝ) 1) s) →
      (∀s∈Icc (0:ℝ) 1,star (U s)*U s=1 ∧ U s*star (U s)=1) →
      (∀x,ContinuousOn (Tx x) (Icc (0:ℝ) 1)) →
      (∀x,∀s∈Icc (0:ℝ) 1,star (Tx x s)=-Tx x s) →
      (∀x s,V x 0 s=0) →
      (∀x l,ContinuousOn (V x l) (Icc (0:ℝ) 1)) →
      (∀x l,∀s∈Icc (0:ℝ) 1,star (V x l s)=-V x l s) →
      (∀x l,∀s∈Icc (0:ℝ) 1,exteriorDoubledLocalCLM
        (spinLightConeBall b (i x) l:Set _) (V x l s)) →
      (∀x l,∀s∈Icc (0:ℝ) 1,‖Tx x s-V x l s‖≤C*Real.exp (-κ*Real.sqrt (Real.sqrt (l:ℝ)))) →
      exteriorLRBothOrientations L b U C₀ (κ/4) := by
  let J₀ := C*(1+Real.exp κ)
  obtain ⟨C₀,hC₀,hProp⟩ := exterior_tfim_lr_flow_ball_of_shells m κ J₀ hκ (by unfold J₀; positivity)
  refine ⟨C₀,hC₀,?_⟩
  intro L b q _ i U Tx V hMult hU0 hU hUnit hTxc hTxs hV0 hVc hVs hVloc hVn
  obtain ⟨N,Φ,hSum,hΦc,hΦs,hΦn,hΦloc⟩ :=
    exterior_lr_shells_from_common_cuts m C κ hC hκ L b i Tx V hTxc hTxs hV0 hVc hVs hVloc hVn
  let T s := ∑x,Tx x s
  let Z (a : Fin N×q) := spinLightConeBall b (i a.2) a.1.val
  let J (a : Fin N×q) := J₀*Real.exp (-κ*Real.sqrt (Real.sqrt (a.1.val:ℝ)))
  intro X l hl A hA t ht rev
  cases rev
  · simpa only [Bool.false_eq_true,ite_false] using
      hProp L b i N U T Φ hMult hU0 hU hUnit hSum hΦc hΦs hΦn hΦloc X l hl A hA t ht
  · let r s := t-t*s
    let W s := U (r s)*star (U t)
    let T' s := (-t:ℝ) • T (r s)
    let Φ' a s := (-t:ℝ) • Φ a (r s)
    obtain ⟨h0,h1,hW,hWU,hSum',hΦc',hΦs',hΦn',hΦloc'⟩ :=
      exterior_lr_reverse_layered_clm_flow U T Φ Z J hU0 hU hUnit hSum hΦc hΦs hΦn hΦloc ht
    have hr := hProp L b i N W T' Φ' hMult h0 hW hWU hSum' hΦc' hΦs' hΦn' hΦloc'
      X l hl A hA 1 (by constructor <;> norm_num)
    have h1' : W 1=star (U t) := h1
    simpa only [ite_true,h1',star_star] using hr

end TFIMCKG
