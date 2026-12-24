module
public import TFIMCKG.DisorderedResamplingLiveSlots
public import TFIMCKG.DisorderedCoinAddress
public import TFIMCKG.DisorderedInactiveCoins
/-! The concrete child address relation: the sampled node's stored
coin is precisely the event that every one of its b child slots is
live. The final layer of children has no additional coin. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def disorderedGWAddressOf (b : ℕ) : (d j : ℕ)→j<d→(Fin j→Fin b)→DisorderedGWAddress b d
  | 0,_,h,_ => (Nat.not_lt_zero _ h).elim
  | _+1,0,_,_ => .inl ()
  | d+1,j+1,h,k => .inr (k 0,disorderedGWAddressOf b d j (Nat.lt_of_succ_lt_succ h) (Fin.tail k))

theorem disorderedGWAddressOf_depth (b d j : ℕ) (h : j<d) (k : Fin j→Fin b) :
    disorderedGWAddressDepth b d (disorderedGWAddressOf b d j h k)=j := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    cases j with
    | zero => rfl
    | succ j => exact congrArg (·+1) (ih j _ (Fin.tail k))

private theorem disordered_finTail_snoc {B : Type*} {j : ℕ} (path : Fin (j+1)→B) (i : B) :
    Fin.tail (Fin.snoc (α:=fun _=>B) path i) =
      Fin.snoc (α:=fun _=>B) (Fin.tail path) i := by
  funext k
  refine Fin.lastCases ?_ (fun t => ?_) k
  · simp [Fin.tail,Fin.succ_last]
  · have he : t.castSucc.succ=t.succ.castSucc := Fin.ext rfl
    change Fin.snoc (α:=fun _=>B) path i t.castSucc.succ =
      Fin.snoc (α:=fun _=>B) (Fin.tail path) i t.castSucc
    rw [he,Fin.snoc_castSucc,Fin.snoc_castSucc]
    rfl

theorem disorderedGW_child_live (b d j : ℕ) (hj : j<d) (w : DisorderedGWCoins b d)
    (k : Fin j→Fin b) (i : Fin b)
    (hLive : disorderedGWLive b d j (disorderedGWCoinsTree b d w) k=true)
    (hCoin : disorderedGWCoinsFlat b d w (disorderedGWAddressOf b d j hj k)=true) :
    disorderedGWLive b d (j+1) (disorderedGWCoinsTree b d w)
      (Fin.snoc (α:=fun _=>Fin b) k i)=true := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    rcases w with ⟨c,cs⟩
    cases j with
    | zero =>
      change c=true at hCoin
      subst c
      cases d <;> rfl
    | succ j =>
      cases c
      · change false=true at hLive
        contradiction
      · change disorderedGWLive b d j (disorderedGWCoinsTree b d (cs (k 0))) (Fin.tail k)=true at hLive
        change disorderedGWCoinsFlat b d (cs (k 0))
          (disorderedGWAddressOf b d j (Nat.lt_of_succ_lt_succ hj) (Fin.tail k))=true at hCoin
        change disorderedGWLive b d (j+1) (disorderedGWCoinsTree b d
          (cs (Fin.snoc (α:=fun _=>Fin b) k i 0))) (Fin.tail (Fin.snoc (α:=fun _=>Fin b) k i))=true
        have h0 : Fin.snoc (α:=fun _=>Fin b) k i 0=k 0 := by
          change Fin.snoc (α:=fun _=>Fin b) k i ((0:Fin (j+1)).castSucc)=k 0
          exact Fin.snoc_castSucc _ _ _
        rw [h0,disordered_finTail_snoc]
        exact ih j (Nat.lt_of_succ_lt_succ hj) (cs (k 0)) (Fin.tail k) hLive hCoin

theorem disorderedGW_liveAddress_eq (b d j : ℕ) (hj : j<d) (w : DisorderedGWTree b d)
    (k : Fin j→Fin b) :
    disorderedGWAddressLive b d w (disorderedGWAddressOf b d j hj k)=disorderedGWLive b d j w k := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rcases w with (u|ws)
      · rfl
      · exact ih j (Nat.lt_of_succ_lt_succ hj) (ws (k 0)) (Fin.tail k)

end TFIMCKG
