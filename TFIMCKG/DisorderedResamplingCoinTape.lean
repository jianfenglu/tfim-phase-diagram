module
public import TFIMCKG.DisorderedResamplingForest
/-! Coupling the branching process to independent coins assigned ahead
of time even to absent nodes. Ignored subtrees have mass exactly one,
so a dummy coin has no effect on the law of the dominating forest. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def DisorderedGWCoins (b : ℕ) : ℕ→Type
  | 0 => Unit
  | d+1 => Bool × (Fin b→DisorderedGWCoins b d)

noncomputable instance disorderedGWCoinsFintype (b : ℕ) : ∀ d,Fintype (DisorderedGWCoins b d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 =>
    letI := disorderedGWCoinsFintype b d
    inferInstanceAs (Fintype (Bool × (Fin b→DisorderedGWCoins b d)))

def disorderedCoinWeight (p : ℝ) (c : Bool) : ℝ := if c then p else 1-p

def disorderedGWCoinsWeight (b : ℕ) (p : ℝ) : (d : ℕ)→DisorderedGWCoins b d→ℝ
  | 0,_ => 1
  | d+1,c => disorderedCoinWeight p c.1 * ∏ i,disorderedGWCoinsWeight b p d (c.2 i)

def disorderedGWCoinsTree (b : ℕ) : (d : ℕ)→DisorderedGWCoins b d→DisorderedGWTree b d
  | 0,c => c
  | d+1,c => if c.1 then .inr (fun i=>disorderedGWCoinsTree b d (c.2 i)) else .inl ()

@[simp] theorem disorderedGWCoinsTree_false (b d : ℕ) (w : Fin b→DisorderedGWCoins b d) :
    disorderedGWCoinsTree b (d+1) (false,w) = .inl () := rfl

@[simp] theorem disorderedGWCoinsTree_true (b d : ℕ) (w : Fin b→DisorderedGWCoins b d) :
    disorderedGWCoinsTree b (d+1) (true,w) = .inr (fun i=>disorderedGWCoinsTree b d (w i)) := rfl

@[simp] theorem disorderedGWCoinsWeight_false (b d : ℕ) (p : ℝ) (w : Fin b→DisorderedGWCoins b d) :
    disorderedGWCoinsWeight b p (d+1) (false,w)= (1-p)*∏ i,disorderedGWCoinsWeight b p d (w i) := rfl

@[simp] theorem disorderedGWCoinsWeight_true (b d : ℕ) (p : ℝ) (w : Fin b→DisorderedGWCoins b d) :
    disorderedGWCoinsWeight b p (d+1) (true,w)= p*∏ i,disorderedGWCoinsWeight b p d (w i) := rfl

theorem disorderedGWCoinsWeight_sum (b : ℕ) (p : ℝ) (d : ℕ) :
    ∑ w,disorderedGWCoinsWeight b p d w=1 := by
  induction d with
  | zero => change (∑ _ : Unit,(1:ℝ))=1; simp
  | succ d ih =>
    change (∑ w : Bool×(Fin b→DisorderedGWCoins b d),disorderedCoinWeight p w.1*
        ∏ i,disorderedGWCoinsWeight b p d (w.2 i))=1
    rw [Fintype.sum_prod_type]
    simp_rw [←Finset.mul_sum]
    have hN : (∑ w : Fin b→DisorderedGWCoins b d,∏ i,disorderedGWCoinsWeight b p d (w i))=1 :=
      (disordered_finiteProduct_sum (fun (_:Fin b)=>disorderedGWCoinsWeight b p d)).trans (by simp [ih])
    rw [hN]
    simp [Fintype.sum_bool,disorderedCoinWeight]

theorem disorderedGWCoinsWeight_tree_push (b : ℕ) (p : ℝ) (d : ℕ) (t : DisorderedGWTree b d) :
    (∑ c : DisorderedGWCoins b d,if disorderedGWCoinsTree b d c=t then
      disorderedGWCoinsWeight b p d c else 0)=disorderedGWWeight b p d t := by
  induction d with
  | zero =>
    change (∑ c : Unit,if c=t then (1:ℝ) else 0)=1
    cases t
    simp
  | succ d ih =>
    change (∑ c : Bool×(Fin b→DisorderedGWCoins b d),
      if disorderedGWCoinsTree b (d+1) c=t then disorderedGWCoinsWeight b p (d+1) c else 0)=_
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    rcases t with (u|ts)
    · cases u
      have hTrue (w : Fin b→DisorderedGWCoins b d) :
          disorderedGWCoinsTree b (d+1) (true,w) ≠ (Sum.inl () : DisorderedGWTree b (d+1)) := by
        change (Sum.inr _ : Unit ⊕ (Fin b→DisorderedGWTree b d)) ≠ Sum.inl ()
        exact Sum.inr_ne_inl
      have hFalse (w : Fin b→DisorderedGWCoins b d) :
          disorderedGWCoinsTree b (d+1) (false,w) = (Sum.inl () : DisorderedGWTree b (d+1)) := rfl
      simp only [if_neg (hTrue _),if_pos (hFalse _),disorderedGWCoinsWeight_false,
        Finset.sum_const_zero,zero_add,disorderedGWWeight]
      rw [←Finset.mul_sum]
      have hN : (∑ w : Fin b→DisorderedGWCoins b d,∏ i,disorderedGWCoinsWeight b p d (w i))=1 :=
        (disordered_finiteProduct_sum (fun (_:Fin b)=>disorderedGWCoinsWeight b p d)).trans
          (by simp [disorderedGWCoinsWeight_sum])
      rw [hN,mul_one]
    · have hFalse (w : Fin b→DisorderedGWCoins b d) :
          disorderedGWCoinsTree b (d+1) (false,w) ≠ (Sum.inr ts : DisorderedGWTree b (d+1)) := by
        change (Sum.inl () : Unit ⊕ (Fin b→DisorderedGWTree b d)) ≠ Sum.inr ts
        exact Sum.inl_ne_inr
      have hTrue (w : Fin b→DisorderedGWCoins b d) :
          disorderedGWCoinsTree b (d+1) (true,w)= (Sum.inr ts : DisorderedGWTree b (d+1)) ↔
            (fun i=>disorderedGWCoinsTree b d (w i))=ts := by
        change ((Sum.inr _ : Unit ⊕ (Fin b→DisorderedGWTree b d))=Sum.inr ts)↔_
        simp
      simp only [if_neg (hFalse _),hTrue,disorderedGWCoinsWeight_true,Finset.sum_const_zero,
        add_zero,disorderedGWWeight]
      let f (i : Fin b) (c : DisorderedGWCoins b d) :=
        if disorderedGWCoinsTree b d c=ts i then disorderedGWCoinsWeight b p d c else 0
      have he (w : Fin b→DisorderedGWCoins b d) :
          (if (fun i=>disorderedGWCoinsTree b d (w i))=ts then
            p*(∏ i,disorderedGWCoinsWeight b p d (w i)) else 0) =
            p*∏ i,f i (w i) := by
        by_cases hw : (fun i=>disorderedGWCoinsTree b d (w i))=ts
        · have hh (i : Fin b) := congrFun hw i
          simp [hw,f,hh]
        · have hh : ∃ i : Fin b,disorderedGWCoinsTree b d (w i) ≠ ts i := by
            by_contra! h
            exact hw (funext h)
          obtain ⟨i,hi⟩ := hh
          rw [if_neg hw,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,hi]),mul_zero]
      simp_rw [he,←Finset.mul_sum]
      have hf : (∑ (w:Fin b→DisorderedGWCoins b d),∏ i,f i (w i))=∏ i,∑ c,f i c :=
        disordered_finiteProduct_sum f
      rw [hf]
      simp [f,ih]
end TFIMCKG
