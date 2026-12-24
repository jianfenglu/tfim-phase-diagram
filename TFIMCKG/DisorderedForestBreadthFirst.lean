module
public import TFIMCKG.DisorderedResamplingCompleteForest
public import TFIMCKG.DisorderedBreadthFirstOrder
public import TFIMCKG.DisorderedCoinComplexExecution
/-! Identify exact stopped tape averaging with exact GW forest
averaging. The sole remaining algorithmic input is equality of the
stopped observable when only unused coins are changed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

abbrev DisorderedForestAddress (b d k : ℕ) := Fin k × DisorderedGWAddress b d

def disorderedGWCoinsForestFlat (b d k : ℕ) :
    DisorderedGWCoinsForest b d k ≃ (DisorderedForestAddress b d k→Bool) where
  toFun w u := disorderedGWCoinsFlat b d (w u.1) u.2
  invFun f i := (disorderedGWCoinsFlat b d).symm (fun z=>f (i,z))
  left_inv w := by
    funext i
    change (disorderedGWCoinsFlat b d).symm (disorderedGWCoinsFlat b d (w i))=w i
    exact (disorderedGWCoinsFlat b d).symm_apply_apply (w i)
  right_inv f := by
    funext i
    exact congrFun ((disorderedGWCoinsFlat b d).apply_symm_apply (fun u=>f (i.1,u))) i.2

def disorderedGWForestScheduledTape (b d k : ℕ)
    (e : Fin (Fintype.card (DisorderedForestAddress b d k)) ≃ DisorderedForestAddress b d k) :
    DisorderedGWCoinsForest b d k ≃ (Fin (Fintype.card (DisorderedForestAddress b d k))→Bool) where
  toFun w i := disorderedGWCoinsForestFlat b d k w (e i)
  invFun f := (disorderedGWCoinsForestFlat b d k).symm (fun a=>f (e.symm a))
  left_inv w := by simp
  right_inv f := by
    funext i
    have h := congrFun ((disorderedGWCoinsForestFlat b d k).apply_symm_apply (fun a=>f (e.symm a))) (e i)
    simpa using h

theorem disorderedGWForestScheduledTape_weight (b d k : ℕ) (p : ℝ)
    (e : Fin (Fintype.card (DisorderedForestAddress b d k)) ≃ DisorderedForestAddress b d k)
    (w : DisorderedGWCoinsForest b d k) :
    disorderedLinearTapeWeight p (disorderedGWForestScheduledTape b d k e w) =
      disorderedGWCoinsForestWeight b d k p w := by
  unfold disorderedLinearTapeWeight disorderedGWCoinsForestWeight
  have h := Fintype.prod_equiv e
    (fun i=>disorderedCoinWeight p (disorderedGWCoinsForestFlat b d k w (e i)))
    (fun a=>disorderedCoinWeight p (disorderedGWCoinsForestFlat b d k w a)) (fun i=>rfl)
  change (∏ i,disorderedCoinWeight p (disorderedGWCoinsForestFlat b d k w (e i)))=_
  rw [h,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  change (∏ a : DisorderedGWAddress b d,disorderedCoinWeight p (disorderedGWCoinsFlat b d (w i) a))=_
  exact (disorderedGWCoinsWeight_eq_flat b p d (w i)).symm

theorem disorderedGWCoinsTree_surjective (b d : ℕ) :
    Function.Surjective (disorderedGWCoinsTree b d) := by
  induction d with
  | zero => intro x; exact ⟨x,rfl⟩
  | succ d ih =>
    intro t
    rcases t with (u|ts)
    · cases u
      have h (d : ℕ) : Nonempty (DisorderedGWCoins b d) := by
        induction d with
        | zero => exact ⟨()⟩
        | succ d ih => exact ⟨(false,fun _=>Classical.choice ih)⟩
      exact ⟨(false,fun _=>Classical.choice (h d)),rfl⟩
    · choose w hw using (fun i=>ih (ts i))
      refine ⟨(true,w),?_⟩
      rw [disorderedGWCoinsTree_true]
      exact congrArg Sum.inr (funext hw)

theorem disorderedGWCoinsForestTree_surjective (b d k : ℕ) :
    Function.Surjective (disorderedGWCoinsForestTree b d k) := by
  intro t
  choose w hw using (fun i=>disorderedGWCoinsTree_surjective b d (t i))
  exact ⟨w,funext hw⟩

theorem disorderedStoppedObservable_forest_realized {S : Type*} (b d k : ℕ) (p : ℝ)
    (e : Fin (Fintype.card (DisorderedForestAddress b d k)) ≃ DisorderedForestAddress b d k)
    (next : ℕ→S→Bool→S) (stop : ℕ→S→Bool) (D : ℕ→S→ℂ)
    (hStep : ∀ t s,D t s=((1-p:ℝ):ℂ)*D (t+1) (next t s false)+(p:ℂ)*D (t+1) (next t s true))
    (t : ℕ) (s : S) :
    let N := Fintype.card (DisorderedForestAddress b d k)
    let path (w : DisorderedGWCoinsForest b d k) :=
      disorderedExecuteStop next stop N t s (disorderedGWForestScheduledTape b d k e w)
    (∀ u v,disorderedGWCoinsForestTree b d k u=disorderedGWCoinsForestTree b d k v →
      D (path u).1 (path u).2=D (path v).1 (path v).2) →
    ∃ F : DisorderedGWForest b d k→ℂ,
      (∀ w,F (disorderedGWCoinsForestTree b d k w)=D (path w).1 (path w).2) ∧
      D t s=∑ u,(disorderedGWForestWeight b d k p u:ℂ)*F u := by
  intro N path hSame
  let rep (u : DisorderedGWForest b d k) := (disorderedGWCoinsForestTree_surjective b d k u).choose
  let F (u : DisorderedGWForest b d k) := D (path (rep u)).1 (path (rep u)).2
  have hRep (u : DisorderedGWForest b d k) : disorderedGWCoinsForestTree b d k (rep u)=u :=
    (disorderedGWCoinsForestTree_surjective b d k u).choose_spec
  have hF (w : DisorderedGWCoinsForest b d k) :
      F (disorderedGWCoinsForestTree b d k w)=D (path w).1 (path w).2 :=
    hSame _ _ (hRep _)
  refine ⟨F,hF,?_⟩
  rw [disorderedCoinExecute_complex_gap p next stop D hStep N t s]
  rw [←Fintype.sum_equiv (disorderedGWForestScheduledTape b d k e)
    (fun w=>(disorderedGWCoinsForestWeight b d k p w:ℂ)*D (path w).1 (path w).2) _
    (fun w=>by dsimp [path]; rw [disorderedGWForestScheduledTape_weight])]
  simp_rw [←hF]
  exact disorderedGWCompleteForest_average b d k p F

end TFIMCKG
