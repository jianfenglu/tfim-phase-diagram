module
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-! The entropy factor 3 per additional square-dual step. An
oriented path cannot immediately reverse its previous direction;
allowing every such word overcounts the self-avoiding paths. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def OrderedDualNonbacktrackWord (back : Fin 4 → Fin 4) (k : ℕ) :=
  {v : Fin (k+1) → Fin 4 //
    ∀ i : Fin k, v i.succ ≠ back (v i.castSucc)}

noncomputable instance orderedDualWordFintype (back : Fin 4→Fin 4) (k : ℕ) :
    Fintype (OrderedDualNonbacktrackWord back k) := by
  unfold OrderedDualNonbacktrackWord
  infer_instance

private def orderedDualDirectionCode (p v : Fin 4) (hv : v≠p) : Fin 3 :=
  Classical.choose (Fin.exists_succAbove_eq_iff.mpr hv)

private theorem orderedDualDirectionCode_spec (p v : Fin 4) (hv : v≠p) :
    p.succAbove (orderedDualDirectionCode p v hv)=v :=
  Classical.choose_spec (Fin.exists_succAbove_eq_iff.mpr hv)

theorem orderedDual_nonbacktrack_word_count (back : Fin 4 → Fin 4) (k : ℕ) :
    Nat.card (OrderedDualNonbacktrackWord back k)≤4*3^k := by
  let f (x : OrderedDualNonbacktrackWord back k) : Fin 4 × (Fin k → Fin 3) :=
    (x.val 0,fun i => orderedDualDirectionCode (back (x.val i.castSucc)) (x.val i.succ) (x.property i))
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    induction i using Fin.induction with
    | zero => exact congrArg Prod.fst h
    | succ i ih =>
      have he := congrFun (congrArg Prod.snd h) i
      have hRec := congrArg₂ (fun a b => (back a).succAbove b) ih he
      exact (orderedDualDirectionCode_spec _ _ (x.property i)).symm.trans
        (hRec.trans (orderedDualDirectionCode_spec _ _ (y.property i)))
  exact (Nat.card_le_card_of_injective f hf).trans_eq (by
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun]
    simp)

theorem orderedDual_contour_count_of_code {D S : Type*} [Finite S]
    (back : Fin 4 → Fin 4) (k : ℕ)
    (code : D → S×OrderedDualNonbacktrackWord back k) (hCode : Function.Injective code) :
    Nat.card D≤Nat.card S*(4*3^k) := by
  letI : Finite (OrderedDualNonbacktrackWord back k) := by
    unfold OrderedDualNonbacktrackWord
    infer_instance
  apply (Nat.card_le_card_of_injective code hCode).trans
  rw [Nat.card_prod]
  exact Nat.mul_le_mul_left _ (orderedDual_nonbacktrack_word_count back k)

end TFIMCKG
