module
public import TFIMCKG.DisorderedForestBreadthFirst
/-! Inactive full-tape coins do not change a scheduled execution,
provided its inactive slots have been made literal no-ops. Two full
tapes with the same tree agree exactly on every active coin. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def disorderedGWAddressLive (b : ℕ) : (d : ℕ)→DisorderedGWTree b d→DisorderedGWAddress b d→Bool
  | 0,_,a => nomatch a
  | _+1,_,.inl _ => true
  | _+1,.inl _,.inr _ => false
  | d+1,.inr w,.inr (i,a) => disorderedGWAddressLive b d (w i) a

theorem disorderedGWCoins_eq_of_live (b d : ℕ) (u v : DisorderedGWCoins b d)
    (h : disorderedGWCoinsTree b d u=disorderedGWCoinsTree b d v) (a : DisorderedGWAddress b d)
    (ha : disorderedGWAddressLive b d (disorderedGWCoinsTree b d u) a=true) :
    disorderedGWCoinsFlat b d u a=disorderedGWCoinsFlat b d v a := by
  induction d with
  | zero => exact Empty.elim a
  | succ d ih =>
    rcases u with ⟨bu,us⟩
    rcases v with ⟨bv,vs⟩
    have hb : bu=bv := by
      cases bu <;> cases bv <;> try rfl
      · change (Sum.inl () : Unit ⊕ (Fin b→DisorderedGWTree b d))=Sum.inr _ at h
        exact (Sum.inl_ne_inr h).elim
      · change (Sum.inr _ : Unit ⊕ (Fin b→DisorderedGWTree b d))=Sum.inl () at h
        exact (Sum.inr_ne_inl h).elim
    subst bv
    rcases a with (r|⟨i,z⟩)
    · rfl
    · cases bu
      · change false=true at ha
        contradiction
      · have hh : (fun i=>disorderedGWCoinsTree b d (us i))=(fun i=>disorderedGWCoinsTree b d (vs i)) := by
          change (Sum.inr _ : Unit ⊕ (Fin b→DisorderedGWTree b d))=Sum.inr _ at h
          exact Sum.inr.inj h
        exact ih (us i) (vs i) (congrFun hh i) z ha

theorem disorderedExecuteStop_ignore {S : Type*} (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool)
    (R : ℕ→S→Prop) (hR : ∀ t s, R t s → ∀ b,R (t+1) (next t s b))
    (n t : ℕ) (s : S) (u v : Fin n→Bool) (hs : R t s)
    (hCoin : ∀ i : Fin n, u i≠v i →
      ∀ x, R (t+i.val) x → next (t+i.val) x false=next (t+i.val) x true) :
    disorderedExecuteStop next stop n t s u=disorderedExecuteStop next stop n t s v := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih =>
    simp only [disorderedExecuteStop]
    split
    · rfl
    · have hHead : next t s (u 0)=next t s (v 0) := by
        by_cases he : u 0=v 0
        · rw [he]
        · have hh := hCoin 0 he s (by simpa using hs)
          cases hu : u 0 <;> cases hv : v 0 <;> simp_all
      rw [←hHead]
      apply ih (t+1) (next t s (u 0)) (Fin.tail u) (Fin.tail v) (hR t s hs (u 0))
      intro i hi x hx
      have hn : t+i.succ.val=t+1+i.val := by simp; omega
      simpa only [hn] using hCoin i.succ hi x (by simpa only [hn] using hx)

end TFIMCKG
