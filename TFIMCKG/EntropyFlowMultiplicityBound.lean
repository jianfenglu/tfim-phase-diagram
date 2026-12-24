module
public import TFIMCKG.EntropyFlowSourceSlots
public import TFIMCKG.RegionalPairIntegral

/-! At most m physical terms per anchor changes the rank-free C–D–L
summation bound by m, independent of volume and of the joint Kraus rank.
Separate source terms are not averaged, nor are their commutators mixed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexOrder

private theorem entropyEndpointIntegral_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (A Y : Matrix n n ℂ) :
    0≤entropyEndpointIntegral hQ A Y := by
  apply integral_nonneg
  intro t
  exact mul_nonneg (by unfold entropyPairWeight; positivity) (norm_nonneg _)

private theorem regionalEntropyHSBound_zero {L : ℕ} {a : Type*} [Fintype a]
    (b : Boundary) (x : Site L) (K g Z t : ℝ) (p : ℕ) (skew : Bool) :
    regionalEntropyHSBound b x K g p skew (fun _ : a=>(0:SpinCutMatrix (Site L))) Z t := by
  let H := hamiltonian_isHermitian L b K g
  let R := entropyGibbsFourthUnit (hamiltonian L b K g) H
  have hfilter : entropyModularFilter H 0 t=0 := by
    rw [entropyModularFilter_eq]
    simp [entropyBareFilter,heisenbergTime,entropyColumnAd]
  have hComm (Y : SpinCutMatrix (Site L)) : entropyWeightedComm R (entropyModularFilter H 0 t) Y=0 := by
    rw [hfilter]
    simp [entropyWeightedComm]
  have hNorm (Y : SpinCutMatrix (Site L)) : 0≤entropyTransportHSquared Y :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg).1
  constructor
  · intro Y
    change (∑ _ : a,entropyTransportHSquared (entropyWeightedComm R (entropyModularFilter H 0 t) Y))≤_
    simpa only [hComm,entropyTransportHSquared,Matrix.conjTranspose_zero,zero_mul,Matrix.trace_zero,
      Complex.zero_re,Finset.sum_const_zero] using
      (mul_nonneg (by positivity : 0≤4*Z^2) (hNorm Y))
  · intro r
    refine ⟨fun _=>0,fun _=>(spinCutAlgebra _).zero_mem,?_⟩
    intro Y
    change (1+(r:ℝ))^(2*p)*(∑ _ : a,entropyTransportHSquared
      (partnerSignedAction skew 0 Y-entropyWeightedComm R (entropyModularFilter H 0 t) Y))≤_
    have hP : partnerSignedAction skew 0 Y=0 := by cases skew <;> simp [partnerSignedAction]
    simpa only [hComm,hP,sub_zero,entropyTransportHSquared,Matrix.conjTranspose_zero,zero_mul,
      Matrix.trace_zero,Complex.zero_re,Finset.sum_const_zero,mul_zero] using
        (mul_nonneg (by positivity : 0≤4*Z^2) (hNorm Y))

set_option maxHeartbeats 650000 in
theorem entropyFlow_pair_abs_of_bounded_multiplicity :
    ∃ D : ℝ,0≤D ∧ ∀ (L : ℕ) (b : Boundary) (K g U : ℝ) (W : TFIMExcitationFrame L),0≤U →
    RegionalTransportFrame b K g W U →
    ∀ {q a : Type} [Fintype q] [Fintype a] (i : q→Site L) (m : ℕ),
    (∀y,(Finset.univ.filter (fun x : q=>i x=y)).card≤m) →
    ∀ (A B : q→a→SpinCutMatrix (Site L)) (Z₁ Z₂ : ℝ),0≤Z₁ → 0≤Z₂ →
    (∀ x t,regionalEntropyHSBound b (i x) K g 4 false (A x) ((1+|t|)^4*Z₁) t) →
    (∀ x t,regionalEntropyHSBound b (i x) K g 4 true (B x) ((1+|t|)^4*Z₂) t) →
    ∀ (Y : SpinCutMatrix (Site L)) (δ : q→a→ℝ) (c : ℝ),0≤c →
    let H := hamiltonian_isHermitian L b K g
    (∀ x j,|δ x j|≤c*entropyEndpointIntegral H (A x j) Y*entropyEndpointIntegral H (B x j) Y) →
    ∑x,∑j,|δ x j|≤(m:ℝ)*(c*D*(1+U)^2*Z₁*Z₂*excitationTransportedNumber W Y) := by
  classical
  obtain ⟨D,hD,hCompare⟩ := tfim_physical_pair_integral.{0}
  refine ⟨D,hD,?_⟩
  intro L b K g U W hU hW q a _ _ i m hm A B Z₁ Z₂ hZ₁ hZ₂ hA hB Y δ c hc H hδ
  obtain ⟨e,he⟩ := entropyFlow_exists_sourceSlots i m hm
  let fill (F : q→a→SpinCutMatrix (Site L)) (s : Site L×Fin m) (j : a) : SpinCutMatrix (Site L) :=
    if h : ∃ x,e x=s then F h.choose j else 0
  let α (k : Fin m) (y : Site L) := fill A (y,k)
  let β (k : Fin m) (y : Site L) := fill B (y,k)
  let ε (k : Fin m) (p : Site L×a) := entropyFlowSourceAt e (p.1,k) (fun x=>|δ x p.2|)
  have hF (skw : Bool) (F : q→a→SpinCutMatrix (Site L)) (Z : ℝ)
      (h : ∀ x t,regionalEntropyHSBound b (i x) K g 4 skw (F x) ((1+|t|)^4*Z) t)
      (k : Fin m) (y : Site L) (t : ℝ) :
      regionalEntropyHSBound b y K g 4 skw (fill F (y,k)) ((1+|t|)^4*Z) t := by
    by_cases hh : ∃x,e x=(y,k)
    · have hx : i hh.choose=y := (he hh.choose).symm.trans (congrArg Prod.fst hh.choose_spec)
      have hEq : fill F (y,k)=F hh.choose := by
        funext j
        simp only [fill,dite_eq_left hh]
      rw [hEq]
      simpa only [hx] using h hh.choose t
    · have hEq : fill F (y,k)=fun _=>0 := by
        funext j
        simp only [fill,dite_eq_right hh]
      rw [hEq]
      exact regionalEntropyHSBound_zero b y K g _ t 4 skw
  have hε (k : Fin m) (p : Site L×a) : |ε k p|≤
      c*entropyEndpointIntegral H (α k p.1 p.2) Y*entropyEndpointIntegral H (β k p.1 p.2) Y := by
    by_cases hh : ∃x,e x=(p.1,k)
    · simp only [ε,entropyFlowSourceAt,α,β,fill,dite_eq_left hh,abs_abs]
      exact hδ _ _
    · simp only [ε,entropyFlowSourceAt,dite_eq_right hh,abs_zero]
      exact mul_nonneg (mul_nonneg hc (entropyEndpointIntegral_nonneg ..)) (entropyEndpointIntegral_nonneg ..)
  have hnon (k : Fin m) (p : Site L×a) : 0≤ε k p := by
    unfold ε entropyFlowSourceAt
    split <;> positivity
  have hslot (k : Fin m) : ∑p,ε k p≤c*D*(1+U)^2*Z₁*Z₂*excitationTransportedNumber W Y := by
    have hs := hCompare L b K g U W hU hW (α k) (β k) Z₁ Z₂ hZ₁ hZ₂
      (hF false A Z₁ hA k) (hF true B Z₂ hB k) Y (ε k) c hc (hε k)
    rwa [abs_of_nonneg (Finset.sum_nonneg fun p _=>hnon k p)] at hs
  have hsums : ∑x,∑j,|δ x j|=∑k,∑p,ε k p := by
    calc
      _ = ∑j,∑x,|δ x j| := Finset.sum_comm
      _ = ∑j,∑p : Site L×Fin m,entropyFlowSourceAt e p (fun x=>|δ x j|) :=
        Finset.sum_congr rfl (fun j _=>entropyFlow_slots_sum e _)
      _ = _ := by
        let F (j : a) (y : Site L) (k : Fin m) := entropyFlowSourceAt e (y,k) (fun x=>|δ x j|)
        have hl : (∑j,∑p : Site L×Fin m,entropyFlowSourceAt e p (fun x=>|δ x j|))=
            ∑j,∑y,∑k,F j y k := by
          apply Finset.sum_congr rfl
          intro j _
          exact Fintype.sum_prod_type _
        have hr : (∑k,∑p,ε k p)=∑k,∑y,∑j,F j y k := by
          apply Finset.sum_congr rfl
          intro k _
          exact Fintype.sum_prod_type _
        rw [hl,hr]
        calc
          _ = ∑y,∑j,∑k,F j y k := Finset.sum_comm
          _ = ∑y,∑k,∑j,F j y k := Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
          _ = _ := Finset.sum_comm
  rw [hsums]
  exact (Finset.sum_le_sum (fun k _=>hslot k)).trans_eq
    (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])

end TFIMCKG
