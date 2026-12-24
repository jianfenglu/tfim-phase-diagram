module
public import TFIMCKG.DisorderedCoinAddress
/-! Exact pushforward of the full independent addressed coin forest
to the padded finite Galton–Watson forest. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

abbrev DisorderedGWCoinsForest (b d k : ℕ) := Fin k→DisorderedGWCoins b d

def disorderedGWCoinsForestWeight (b d k : ℕ) (p : ℝ) (w : DisorderedGWCoinsForest b d k) : ℝ :=
  ∏ i,disorderedGWCoinsWeight b p d (w i)

def disorderedGWCoinsForestTree (b d k : ℕ) (w : DisorderedGWCoinsForest b d k) :
    DisorderedGWForest b d k := fun i=>disorderedGWCoinsTree b d (w i)

theorem disorderedGWCompleteForestWeight_push (b d k : ℕ) (p : ℝ) (t : DisorderedGWForest b d k) :
    (∑ w : DisorderedGWCoinsForest b d k,if disorderedGWCoinsForestTree b d k w=t then
      disorderedGWCoinsForestWeight b d k p w else 0)=disorderedGWForestWeight b d k p t := by
  let f (i : Fin k) (c : DisorderedGWCoins b d) :=
        if disorderedGWCoinsTree b d c=t i then disorderedGWCoinsWeight b p d c else 0
  have he (w : DisorderedGWCoinsForest b d k) :
      (if disorderedGWCoinsForestTree b d k w=t then disorderedGWCoinsForestWeight b d k p w else 0) =
        ∏ i,f i (w i) := by
    by_cases hw : disorderedGWCoinsForestTree b d k w=t
    · have h(i : Fin k) : disorderedGWCoinsTree b d (w i)=t i := congrFun hw i
      simp [hw,f,disorderedGWCoinsForestWeight,h]
    · have hh : ∃ i : Fin k,disorderedGWCoinsTree b d (w i)≠t i := by
        by_contra! h
        exact hw (funext h)
      obtain ⟨i,hi⟩ := hh
      rw [if_neg hw,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,hi])]
  simp_rw [he]
  have hf : (∑ w : DisorderedGWCoinsForest b d k,∏ i,f i (w i))=∏ i,∑ c,f i c :=
    disordered_finiteProduct_sum f
  rw [hf]
  exact Finset.prod_congr rfl (fun i _=>disorderedGWCoinsWeight_tree_push b p d (t i))

theorem disorderedGWCompleteForest_average (b d k : ℕ) (p : ℝ) (F : DisorderedGWForest b d k→ℂ) :
    (∑ w : DisorderedGWCoinsForest b d k,(disorderedGWCoinsForestWeight b d k p w:ℂ)*
        F (disorderedGWCoinsForestTree b d k w)) =
      ∑ t : DisorderedGWForest b d k,(disorderedGWForestWeight b d k p t:ℂ)*F t := by
  simp_rw [←disorderedGWCompleteForestWeight_push b d k p,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  let t := disorderedGWCoinsForestTree b d k w
  rw [Finset.sum_eq_single t]
  · simp [t]
  · intro v _ hv
    simp [show disorderedGWCoinsForestTree b d k w≠v from Ne.symm hv]
  · simp

end TFIMCKG
