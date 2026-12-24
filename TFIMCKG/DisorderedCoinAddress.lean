module
public import TFIMCKG.DisorderedCoinExecution
/-! Flatten the complete b-ary tape into independently weighted
addressed coins. This permits a fixed list of all possible nodes
in breadth-first order, with arbitrary inactive entries as dummies. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def DisorderedGWAddress (b : ℕ) : ℕ→Type
  | 0 => Empty
  | d+1 => Unit ⊕ (Fin b × DisorderedGWAddress b d)

noncomputable instance disorderedGWAddressFintype (b : ℕ) : ∀ d,Fintype (DisorderedGWAddress b d)
  | 0 => inferInstanceAs (Fintype Empty)
  | d+1 =>
    letI := disorderedGWAddressFintype b d
    inferInstanceAs (Fintype (Unit ⊕ (Fin b×DisorderedGWAddress b d)))

def disorderedGWAddressDepth (b : ℕ) : (d : ℕ)→DisorderedGWAddress b d→ℕ
  | 0,a => nomatch a
  | d+1,.inl _ => 0
  | d+1,.inr a => disorderedGWAddressDepth b d a.2+1

def disorderedGWCoinsFlat (b : ℕ) : (d : ℕ)→(DisorderedGWCoins b d ≃ (DisorderedGWAddress b d→Bool))
  | 0 => {
    toFun := fun _ a=>nomatch a
    invFun := fun _=>()
    left_inv := fun x=>by cases x; rfl
    right_inv := fun f=>funext (fun a=>nomatch a) }
  | d+1 => {
    toFun := fun c a=>match a with
      | .inl _ => c.1
      | .inr (i,t) => disorderedGWCoinsFlat b d (c.2 i) t
    invFun := fun f=>(f (.inl ()),fun i=>(disorderedGWCoinsFlat b d).symm (fun t=>f (.inr (i,t))))
    left_inv := fun c=>by
      apply Prod.ext
      · rfl
      · funext i
        exact (disorderedGWCoinsFlat b d).symm_apply_apply _
    right_inv := fun f=>by
      funext a
      rcases a with (u|⟨i,t⟩)
      · cases u; rfl
      · exact congrFun ((disorderedGWCoinsFlat b d).apply_symm_apply (fun u=>f (.inr (i,u)))) t }

theorem disorderedGWCoinsWeight_eq_flat (b : ℕ) (p : ℝ) (d : ℕ) (c : DisorderedGWCoins b d) :
    disorderedGWCoinsWeight b p d c =
      ∏ a : DisorderedGWAddress b d,disorderedCoinWeight p (disorderedGWCoinsFlat b d c a) := by
  induction d with
  | zero => change (1:ℝ)=∏ _ : Empty,_; simp
  | succ d ih =>
    change (disorderedCoinWeight p c.1 * ∏ i,disorderedGWCoinsWeight b p d (c.2 i))=
      ∏ a : Unit ⊕ (Fin b×DisorderedGWAddress b d),
        disorderedCoinWeight p (disorderedGWCoinsFlat b (d+1) c a)
    rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
    simp only [Fintype.prod_unique]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact ih (c.2 i)

end TFIMCKG
