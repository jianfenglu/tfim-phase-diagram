module
public import TFIMCKG.EntropyFlowPolynomialLRForward
public import TFIMCKG.ExteriorLRCommonCutFlow

/-! Physical polynomial shell decomposition and both time orientations for the
actual V generator. Uses the completed finite Duhamel machinery; does not
identify this transport with U. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 1600000 in
theorem entropyFlow_polynomial_shells_from_common_cuts
    (C : ℝ) (hC : 0≤C) (L : ℕ) (b : Boundary)
    {q : Type} [Fintype q] (i : q→Site L)
    (Tx : q→ℝ→ExteriorLROp (Site L)) (V : q→ℕ→ℝ→ExteriorLROp (Site L))
    (hTxc : ∀x,ContinuousOn (Tx x) (Icc (0:ℝ) 1))
    (hTxs : ∀x,∀s∈Icc (0:ℝ) 1,star (Tx x s)=-Tx x s)
    (hV0 : ∀x s,V x 0 s=0)
    (hVc : ∀x l,ContinuousOn (V x l) (Icc (0:ℝ) 1))
    (hVs : ∀x l,∀s∈Icc (0:ℝ) 1,star (V x l s)=-V x l s)
    (hVloc : ∀x l,∀s∈Icc (0:ℝ) 1,exteriorDoubledLocalCLM
      (spinLightConeBall b (i x) l:Set (Site L)) (V x l s))
    (hVn : ∀x l,∀s∈Icc (0:ℝ) 1,‖Tx x s-V x l s‖≤C*entropyFlowLRWeight 16 (l:ℝ)) :
    ∃ (N : ℕ) (Φ : Fin N×q→ℝ→ExteriorLROp (Site L)),
      (∀s∈Icc (0:ℝ) 1,(∑x,Tx x s)=∑a,Φ a s) ∧
      (∀a,ContinuousOn (Φ a) (Icc (0:ℝ) 1)) ∧
      (∀a,∀s∈Icc (0:ℝ) 1,star (Φ a s)=-Φ a s) ∧
      (∀a,∀s∈Icc (0:ℝ) 1,‖Φ a s‖≤C*(1+(2:ℝ)^16)*entropyFlowLRWeight 16 (a.1.val:ℝ)) ∧
      (∀a,∀s∈Icc (0:ℝ) 1,exteriorDoubledLocalCLM
        (spinLightConeBall b (i a.2) a.1.val:Set (Site L)) (Φ a s)) := by
  classical
  let R := exteriorLRBallSaturation (L:=L) b
  have hR : 0<R := by unfold R exteriorLRBallSaturation; omega
  let W x l s := if l<R then V x l s else Tx x s
  have hW0 (x : q) (s : ℝ) : W x 0 s=0 := by simp [W,hR,hV0]
  have hWR (x : q) (s : ℝ) : W x R s=Tx x s := by simp [W]
  have hWc (x : q) (l : ℕ) : ContinuousOn (W x l) (Icc (0:ℝ) 1) := by
    by_cases h : l<R
    · simpa [W,h] using hVc x l
    · simpa [W,h] using hTxc x
  have hWs (x : q) (l : ℕ) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      star (W x l s)=-W x l s := by
    by_cases h : l<R <;> simp [W,h,hVs x l s hs,hTxs x s hs]
  have hWloc (x : q) (l : ℕ) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      exteriorDoubledLocalCLM (spinLightConeBall b (i x) l:Set (Site L)) (W x l s) := by
    by_cases h : l<R
    · simpa [W,h] using hVloc x l s hs
    · rw [exterior_lr_open_ball_saturated b (i x) (Nat.le_of_not_gt h)]
      exact exterior_lr_full_doubled_support _
  have hWn (x : q) (l : ℕ) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      ‖Tx x s-W x l s‖≤C*entropyFlowLRWeight 16 (l:ℝ) := by
    by_cases h : l<R
    · simpa [W,h] using hVn x l s hs
    · simp only [W,ite_eq_right h,sub_self,norm_zero]
      exact mul_nonneg hC (entropyFlowLRWeight_nonneg _ _ (Nat.cast_nonneg _))
  let Δ (x : q) (l : ℕ) (s : ℝ) := W x l s-W x (l-1) s
  refine ⟨R+1,fun a s=>Δ a.2 a.1.val s,?_,?_,?_,?_,?_⟩
  · intro s _
    rw [Fintype.sum_prod_type]
    have hswap : (∑ a : Fin (R+1), ∑ x : q,Δ x a.val s)=
        ∑ x : q,∑ a : Fin (R+1),Δ x a.val s := Finset.sum_comm
    rw [hswap]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fin.sum_univ_eq_sum_range (fun l=>Δ x l s) (R+1),
      Finset.sum_range_succ']
    change Tx x s=(∑ l∈Finset.range R,(W x (l+1) s-W x l s))+Δ x 0 s
    have he (n : ℕ) : (∑ l∈Finset.range n,(W x (l+1) s-W x l s))=W x n s-W x 0 s := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,ih]
        abel
    rw [he,hWR,hW0]
    simp [Δ]
  · intro a
    exact (hWc a.2 _).sub (hWc a.2 _)
  · intro a s hs
    change star (W a.2 a.1.val s-W a.2 (a.1.val-1) s)=-(W a.2 a.1.val s-W a.2 (a.1.val-1) s)
    have he (A B : ExteriorLROp (Site L)) : star (A-B)=star A-star B :=
      map_sub ContinuousLinearMap.adjoint A B
    rw [he,hWs _ _ _ hs,hWs _ _ _ hs]
    abel
  · intro a s hs
    let x := a.2
    let l := a.1.val
    let prev := l-1
    let f (n : ℕ) := entropyFlowLRWeight 16 (n:ℝ)
    have hl : (l:ℝ)≤(prev:ℝ)+1 := by
      have hn : l≤prev+1 := by unfold prev; omega
      exact_mod_cast hn
    have hf : 1+(l:ℝ)≤2*(1+(prev:ℝ)) := by linarith [Nat.cast_nonneg (α:=ℝ) prev]
    have he : f prev≤(2:ℝ)^16*f l := by
      unfold f entropyFlowLRWeight
      rw [mul_one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simpa only [one_mul,mul_pow] using
        pow_le_pow_left₀ (show 0≤1+(l:ℝ) by positivity) hf 16
    change ‖W x l s-W x prev s‖≤C*(1+(2:ℝ)^16)*f l
    calc
      _ = ‖-(Tx x s-W x l s)+(Tx x s-W x prev s)‖ := by congr 1; abel
      _ ≤ ‖Tx x s-W x l s‖+‖Tx x s-W x prev s‖ := by
        simpa only [norm_neg] using norm_add_le (-(Tx x s-W x l s)) (Tx x s-W x prev s)
      _ ≤ C*f l+C*f prev :=
        add_le_add (hWn x l s hs) (hWn x prev s hs)
      _ ≤ _ := (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hC)).trans_eq (by ring)
  · intro a s hs
    refine exterior_doubled_local_clm_sub (hWloc a.2 _ s hs) ?_
    refine exterior_lr_doubled_support_mono ?_ (hWloc a.2 (a.1.val-1) s hs)
    intro y hy
    exact (mem_spinLightConeBall_iff_dist b _ _ _).mpr
      (((mem_spinLightConeBall_iff_dist b _ _ _).mp hy).trans_le (Nat.sub_le ..))

def entropyFlowLRBothPolynomial (L : ℕ) (b : Boundary) (U : ℝ→ExteriorLROp (Site L))
    (C₀ : ℝ) : Prop :=
  ∀ (X : Finset (Site L)) (l : ℕ),0<l→
    ∀ (A : ExteriorLROp (Site L)),exteriorDoubledLocalCLM (X:Set (Site L)) A →
    ∀ t∈Icc (0:ℝ) 1, ∀ rev : Bool,
    let S := exteriorLRSpinNeighborhood b X l
    let D := if rev then U t*A*star (U t) else star (U t)*A*U t
    let V := exteriorLRPairedTwirl S D
    exteriorDoubledLocalCLM (S:Set (Site L)) V ∧
    ‖D-V‖≤C₀*(X.card:ℝ)*‖A‖*entropyFlowLRWeight 8 (l:ℝ)

set_option maxHeartbeats 1600000 in
theorem entropyFlow_tfim_lr_polynomial_both
    (m : ℕ) (C : ℝ) (hC : 0≤C) :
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
      (∀x l,∀s∈Icc (0:ℝ) 1,‖Tx x s-V x l s‖≤C*entropyFlowLRWeight 16 (l:ℝ)) →
      entropyFlowLRBothPolynomial L b U C₀ := by
  let J₀ := C*(1+(2:ℝ)^16)
  obtain ⟨C₀,hC₀,hProp⟩ := entropyFlow_tfim_lr_polynomial_forward m J₀ (by unfold J₀; positivity)
  refine ⟨C₀,hC₀,?_⟩
  intro L b q _ i U Tx V hMult hU0 hU hUnit hTxc hTxs hV0 hVc hVs hVloc hVn
  obtain ⟨N,Φ,hSum,hΦc,hΦs,hΦn,hΦloc⟩ :=
    entropyFlow_polynomial_shells_from_common_cuts C hC L b i Tx V hTxc hTxs hV0 hVc hVs hVloc hVn
  let T s := ∑x,Tx x s
  let Z (a : Fin N×q) := spinLightConeBall b (i a.2) a.1.val
  let J (a : Fin N×q) := J₀*entropyFlowLRWeight 16 (a.1.val:ℝ)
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
