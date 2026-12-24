module
public import TFIMCKG.DisorderedWorldlineConditional
public import TFIMCKG.DisorderedPhysicalPinBudget
public import TFIMCKG.DisorderedPinnedGridInfluence
/-! The conditional positive worldline weight equals the positive Trotter
weight on the free sites, with crossing bonds contributing prescribed
signed fields. The ledger lists each touched physical bond exactly once;
different crossing bonds with the same frozen endpoint are not collapsed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

private theorem disorderedField_bond_sum {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] {N : ℕ} (f : E→V) (q : ℝ) (σ : Fin N→E→Bool)
    (s : SpinConfig (Fin N×V)) (j : Fin N) :
    (∑ x : V,disorderedSignedSpatialField f q σ (j,x)*spin (s (j,x))) =
      ∑ e : E,q*spin (s (j,f e))*spin (σ j e) := by
  unfold disorderedSignedSpatialField
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [ite_mul,zero_mul]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ring

variable {L M : ℕ} {E Pn Cl : Type*} [Fintype E] [Fintype Pn] [Fintype Cl]

def disorderedPathAsIsing {V : Type*} (a : Fin (M+1)→SpinConfig V) :
    SpinConfig (Fin (M+1)×V) := fun z=>a z.1 z.2

def disorderedPathIsingEquiv (M : ℕ) (V : Type*) :
    (Fin (M+1)→SpinConfig V)≃SpinConfig (Fin (M+1)×V) where
  toFun := disorderedPathAsIsing
  invFun s j x := s (j,x)
  left_inv _ := rfl
  right_inv s := by funext z; cases z; rfl

theorem disorderedConditionalWeight_eq_trotter (bnd : Boundary) (U : Finset (Site L))
    (P : Finset U) (src dst : E→P) (pin : Pn→P) (collar : Cl→P)
    (pinOut : Pn→SpinOutside P) (collarOut : Cl→SpinOutside P)
    (ledger : (E ⊕ (Pn ⊕ Cl)) ≃ {e // e∈disorderedTouchedBonds bnd (P.image Subtype.val)})
    (hI : ∀ e,(ledger (.inl e)).1={ (src e).1.1, (dst e).1.1 })
    (hP : ∀ z,(ledger (.inr (.inl z))).1={ (pin z).1.1, (pinOut z).1.1 })
    (hC : ∀ z,(ledger (.inr (.inr z))).1={ (collar z).1.1, (collarOut z).1.1 })
    (K g t : ℝ) (a : Fin (M+1)→SpinConfig P) (b : Fin (M+1)→SpinConfig (SpinOutside P)) :
    disorderedPhysicalCondWeight bnd U P K g t a b =
    disorderedPhysicalTrotterWeight src dst (fun _=>t*K) (t*g)
      (fun i=>disorderedSignedSpatialField pin (t*K) (fun j z=>b j (pinOut z)) i+
        disorderedSignedSpatialField collar (t*K) (fun j z=>b j (collarOut z)) i)
      (disorderedPathAsIsing a) := by
  let s := disorderedPathAsIsing a
  let pinPath (j : Fin (M+1)) (z : Pn) := b j (pinOut z)
  let collarPath (j : Fin (M+1)) (z : Cl) := b j (collarOut z)
  let F (j : Fin (M+1)) (u : Site L) :=
    (disorderedMeshRegister U).symm (fun _=>false, disorderedPathJoin P a b j) u
  have hIn (j : Fin (M+1)) (x : P) : F j x.1.1 = a j x := by
    have h₁ := congrArg (fun p : SpinConfig (SpinOutside U) × SpinConfig U=>p.2 x.1)
      ((disorderedMeshRegister U).apply_symm_apply (fun _=>false,disorderedPathJoin P a b j))
    have h₂ := congrArg (fun p : SpinConfig P × SpinConfig (SpinOutside P)=>p.1 x)
      ((spinRegisterSplit P).apply_symm_apply (a j,b j))
    exact h₁.trans h₂
  have hOut (j : Fin (M+1)) (x : SpinOutside P) : F j x.1.1 = b j x := by
    have h₁ := congrArg (fun p : SpinConfig (SpinOutside U) × SpinConfig U=>p.2 x.1)
      ((disorderedMeshRegister U).apply_symm_apply (fun _=>false,disorderedPathJoin P a b j))
    have h₂ := congrArg (fun p : SpinConfig P × SpinConfig (SpinOutside P)=>p.2 x)
      ((spinRegisterSplit P).apply_symm_apply (a j,b j))
    exact h₁.trans h₂
  have hPair (z : E ⊕ (Pn ⊕ Cl)) (x y : Site L) (hz : (ledger z).1={x,y})
      (j : Fin (M+1)) :
      (∏ u ∈ (ledger z).1,spin (F j u))=spin (F j x)*spin (F j y) := by
    have hCard : (ledger z).1.card=2 := card_bond (Finset.mem_filter.mp (ledger z).2).1
    have hne : x≠y := by
      intro h
      subst y
      simp [hz] at hCard
    rw [hz,Finset.prod_pair hne]
  have hEnergy (j : Fin (M+1)) :
      t*disorderedInteriorWeight bnd U (P.image Subtype.val) K (disorderedPathJoin P a b j)=
        (∑ e : E,(t*K)*spin (a j (src e))*spin (a j (dst e)))+
        (∑ e : Pn,(t*K)*spin (a j (pin e))*spin (pinPath j e))+
        (∑ e : Cl,(t*K)*spin (a j (collar e))*spin (collarPath j e)) := by
    let T := disorderedTouchedBonds bnd (P.image Subtype.val)
    change t*(K*(∑ e ∈ T,∏ u ∈ e,spin (F j u)))=_
    rw [show (∑ e ∈ T,∏ u ∈ e,spin (F j u)) =
        ∑ e : T,∏ u ∈ e.1,spin (F j u) from Finset.sum_subtype T (fun _=>Iff.rfl) _]
    rw [← Fintype.sum_equiv ledger (fun z=>∏ u ∈ (ledger z).1,spin (F j u))
      (fun e=>∏ u ∈ e.1,spin (F j u)) (fun _=>rfl), Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp_rw [mul_add,Finset.mul_sum]
    have h₁ : (∑ e : E,t*(K*(∏ u ∈ (ledger (.inl e)).1,spin (F j u)))) =
        ∑ e : E,(t*K)*spin (a j (src e))*spin (a j (dst e)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [hPair _ _ _ (hI e),hIn,hIn]
      ring
    have h₂ : (∑ e : Pn,t*(K*(∏ u ∈ (ledger (.inr (.inl e))).1,spin (F j u)))) =
        ∑ e : Pn,(t*K)*spin (a j (pin e))*spin (pinPath j e) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [hPair _ _ _ (hP e),hIn,hOut]
      dsimp [pinPath]
      ring
    have h₃ : (∑ e : Cl,t*(K*(∏ u ∈ (ledger (.inr (.inr e))).1,spin (F j u)))) =
        ∑ e : Cl,(t*K)*spin (a j (collar e))*spin (collarPath j e) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [hPair _ _ _ (hC e),hIn,hOut]
      dsimp [collarPath]
      ring
    rw [h₁,h₂,h₃]
    ring
  unfold disorderedPhysicalCondWeight disorderedPhysicalTrotterWeight
  have hSpace : (∏ j,Real.exp (t*disorderedInteriorWeight bnd U (P.image Subtype.val) K
      (disorderedPathJoin P a b j))) =
    (∏ j : Fin (M+1),∏ e : E,Real.exp ((t*K)*spin (a j (src e))*spin (a j (dst e)))) *
      Real.exp (∑ i, (disorderedSignedSpatialField pin (t*K) pinPath i+
        disorderedSignedSpatialField collar (t*K) collarPath i)*spin (s i)) := by
    simp only [←Real.exp_sum,←Real.exp_add]
    apply congrArg Real.exp
    rw [Fintype.sum_prod_type]
    simp_rw [hEnergy,add_mul,Finset.sum_add_distrib,
      disorderedField_bond_sum pin (t*K) pinPath s,
      disorderedField_bond_sum collar (t*K) collarPath s]
    unfold s disorderedPathAsIsing
    ring
  rw [hSpace]
  unfold disorderedPositiveTemporal disorderedPathAsIsing s collarPath pinPath
  simp only [disorderedPathAsIsing]
  ring


theorem disorderedConditionalCenterMean_eq_trotter
    (bnd : Boundary) (U : Finset (Site L)) (P : Finset U)
    (src dst : E→P) (pin : Pn→P) (collar : Cl→P)
    (pinOut : Pn→SpinOutside P) (collarOut : Cl→SpinOutside P)
    (ledger : (E ⊕ (Pn ⊕ Cl)) ≃ {e // e∈disorderedTouchedBonds bnd (P.image Subtype.val)})
    (hI : ∀ e,(ledger (.inl e)).1={ (src e).1.1, (dst e).1.1 })
    (hP : ∀ z,(ledger (.inr (.inl z))).1={ (pin z).1.1, (pinOut z).1.1 })
    (hC : ∀ z,(ledger (.inr (.inr z))).1={ (collar z).1.1, (collarOut z).1.1 })
    (K g t : ℝ) (b : Fin (M+1)→SpinConfig (SpinOutside P))
    (x : P) (H : (Fin (M+1)→Bool)→ℝ) :
    let W := disorderedPhysicalCondWeight bnd U P K g t
    let B := disorderedPhysicalTrotterWeight src dst (fun _=>t*K) (t*g)
      (fun i=>disorderedSignedSpatialField pin (t*K) (fun j z=>b j (pinOut z)) i+
        disorderedSignedSpatialField collar (t*K) (fun j z=>b j (collarOut z)) i)
    disorderedLawMean (disorderedFiniteMarginal (fun a=>disorderedWorldlineProb W a b)
      (fun a j=>a j x)) H =
    disorderedLawMean (disorderedSpinNormalized B) (fun s=>H (fun j=>s (j,x))) := by
  intro W B
  let e := disorderedPathIsingEquiv M P
  have hWeight (a : Fin (M+1)→SpinConfig P) : W a b=B (e a) :=
    disorderedConditionalWeight_eq_trotter bnd U P src dst pin collar pinOut collarOut
      ledger hI hP hC K g t a b
  have hZ : disorderedWorldlineQ W b=∑ s,B s :=
    Fintype.sum_equiv e (fun a=>W a b) B hWeight
  rw [disorderedLawMean_marginal]
  unfold disorderedLawMean
  apply Fintype.sum_equiv e
  intro a
  unfold disorderedWorldlineProb disorderedSpinNormalized
  dsimp only [Function.comp_apply]
  rw [hWeight,hZ]
  rfl

end TFIMCKG
