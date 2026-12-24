module
public import TFIMCKG.ExteriorFastDynamicsEndpoint
public import TFIMCKG.ExteriorLRFlowBall
public import TFIMCKG.SpinLocalAlgebraFull

/-! Exact finite layered reconstruction of a continuous skew path with
canonical open-ball cuts. The saturation radius depends on the box, but
the envelope for each shell does not. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exterior_lr_full_doubled_support (A : ExteriorLROp ι) :
    exteriorDoubledLocalCLM (Set.univ : Set ι) A := by
  let e := exteriorLRPairedMap ι
  have hp : excitationPairedSet (Finset.univ : Finset ι)=Finset.univ := by
    ext x
    simp [excitationPairedSet]
  have hM : e.symm A∈spinCutAlgebra
      (excitationPairedSet (Finset.univ : Finset ι) : Set (ι×Bool)) := by
    rw [hp,Finset.coe_univ,fullSpinAlgebra_eq_top]
    trivial
  have h := exterior_lr_paired_supported_to_clm _ hM
  change exteriorDoubledLocalCLM (↑(Finset.univ : Finset ι) : Set ι) (e (e.symm A)) at h
  simpa only [e.apply_symm_apply,Finset.coe_univ] using h

theorem exterior_lr_doubled_support_mono {X Y : Set ι} (hXY : X⊆Y)
    {A : ExteriorLROp ι} (hA : exteriorDoubledLocalCLM X A) :
    exteriorDoubledLocalCLM Y A := by
  obtain ⟨G,hG,hGA⟩ := hA
  exact ⟨G,spinDoubledAlgebra_mono hXY hG,hGA⟩

/-- Use a total distance bound to avoid a nonempty-box convention. A genuine
diameter can be substituted, since only the strict inequality is used. -/
def exteriorLRBallSaturation {L : ℕ} (b : Boundary) : ℕ :=
  1+∑ u : Site L,∑ v : Site L,(tfimCutGraph L b).dist u v

theorem exterior_lr_open_ball_saturated {L : ℕ} (b : Boundary) (x : Site L) {l : ℕ}
    (hl : exteriorLRBallSaturation (L:=L) b≤l) :
    (spinLightConeBall b x l:Set (Site L))=Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  change y∈spinLightConeBall b x l
  apply (mem_spinLightConeBall_iff_dist b x y l).mpr
  have hdist : (tfimCutGraph L b).dist x y≤(∑ u : Site L,∑ v : Site L,(tfimCutGraph L b).dist u v) :=
    (Finset.single_le_sum (fun v _=>Nat.zero_le ((tfimCutGraph L b).dist x v))
        (Finset.mem_univ y)).trans
      (Finset.single_le_sum (fun u _=>Nat.zero_le (∑ v : Site L,(tfimCutGraph L b).dist u v))
        (Finset.mem_univ x))
  unfold exteriorLRBallSaturation at hl
  omega

theorem exterior_lr_physical_quartic_cut_zero (L : ℕ) (b : Boundary) (K g k : ℝ)
    (i : Site L) (R : ℕ) (hR : 0<R) (D : ℝ) (hD : 1≤D)
    (X : SpinCutMatrix (Site L)) :
    exteriorPhysicalQuarticCutApprox L b K g k i R hR D hD 0 X=0 := by
  obtain ⟨_,hpre,_,_⟩ := exterior_quartic_cut_index_spec R hR D hD 0
  have hz : exteriorQuarticCutIndex R hR D hD 0=0 := by
    by_contra hn
    have hh := hpre 0 (Nat.pos_of_ne_zero hn)
    have hp : 0<D*(1+(exteriorDyadicRadius R 0:ℝ))^4 := by positivity
    norm_num at hh
    linarith
  simp [exteriorPhysicalQuarticCutApprox,hz]

set_option maxHeartbeats 1600000 in
theorem exterior_lr_shells_from_common_cuts
    (m : ℕ) (C κ : ℝ) (hC : 0≤C) (hκ : 0<κ) (L : ℕ) (b : Boundary)
    {q : Type} [Fintype q] (i : q→Site L)
    (Tx : q→ℝ→ExteriorLROp (Site L)) (V : q→ℕ→ℝ→ExteriorLROp (Site L))
    (hTxc : ∀x,ContinuousOn (Tx x) (Icc (0:ℝ) 1))
    (hTxs : ∀x,∀s∈Icc (0:ℝ) 1,star (Tx x s)=-Tx x s)
    (hV0 : ∀x s,V x 0 s=0)
    (hVc : ∀x l,ContinuousOn (V x l) (Icc (0:ℝ) 1))
    (hVs : ∀x l,∀s∈Icc (0:ℝ) 1,star (V x l s)=-V x l s)
    (hVloc : ∀x l,∀s∈Icc (0:ℝ) 1,exteriorDoubledLocalCLM
      (spinLightConeBall b (i x) l:Set (Site L)) (V x l s))
    (hVn : ∀x l,∀s∈Icc (0:ℝ) 1,‖Tx x s-V x l s‖≤C*Real.exp (-κ*Real.sqrt (Real.sqrt (l:ℝ)))) :
    ∃ (N : ℕ) (Φ : Fin N×q→ℝ→ExteriorLROp (Site L)),
      (∀s∈Icc (0:ℝ) 1,(∑x,Tx x s)=∑a,Φ a s) ∧
      (∀a,ContinuousOn (Φ a) (Icc (0:ℝ) 1)) ∧
      (∀a,∀s∈Icc (0:ℝ) 1,star (Φ a s)=-Φ a s) ∧
      (∀a,∀s∈Icc (0:ℝ) 1,‖Φ a s‖≤C*(1+Real.exp κ)*
        Real.exp (-κ*Real.sqrt (Real.sqrt (a.1.val:ℝ)))) ∧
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
      ‖Tx x s-W x l s‖≤C*Real.exp (-κ*Real.sqrt (Real.sqrt (l:ℝ))) := by
    by_cases h : l<R
    · simpa [W,h] using hVn x l s hs
    · simp only [W,if_neg h,sub_self,norm_zero]
      positivity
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
    let f (n : ℕ) := Real.sqrt (Real.sqrt (n:ℝ))
    have hl : (l:ℝ)≤(prev:ℝ)+1 := by
      have hn : l≤prev+1 := by unfold prev; omega
      exact_mod_cast hn
    have hf : f l≤f prev+1 := by
      simpa [f] using exterior_lr_quarter_root_triangle (l:ℝ) (prev:ℝ) 1 (by positivity) (by norm_num) hl
    have he : Real.exp (-κ*f prev)≤Real.exp κ*Real.exp (-κ*f l) := by
      rw [←Real.exp_add,Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left hf hκ.le]
    change ‖W x l s-W x prev s‖≤C*(1+Real.exp κ)*Real.exp (-κ*f l)
    calc
      _ = ‖-(Tx x s-W x l s)+(Tx x s-W x prev s)‖ := by congr 1; abel
      _ ≤ ‖Tx x s-W x l s‖+‖Tx x s-W x prev s‖ := by
        simpa only [norm_neg] using norm_add_le (-(Tx x s-W x l s)) (Tx x s-W x prev s)
      _ ≤ C*Real.exp (-κ*f l)+C*Real.exp (-κ*f prev) :=
        add_le_add (hWn x l s hs) (hWn x prev s hs)
      _ ≤ _ := (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hC)).trans_eq (by ring)
  · intro a s hs
    refine exterior_doubled_local_clm_sub (hWloc a.2 _ s hs) ?_
    refine exterior_lr_doubled_support_mono ?_ (hWloc a.2 (a.1.val-1) s hs)
    intro y hy
    exact (mem_spinLightConeBall_iff_dist b _ _ _).mpr
      (((mem_spinLightConeBall_iff_dist b _ _ _).mp hy).trans_le (Nat.sub_le ..))

end TFIMCKG
