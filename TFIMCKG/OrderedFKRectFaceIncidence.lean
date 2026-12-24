module
public import TFIMCKG.OrderedFKRectFaceChart

/-! Degree-four incident-coupling budget of the actual rectangular
grid including boundary and corner sites. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedRectFaceIncident_card_le {n h : ℕ} (x : OrderedRectSite n h) :
    (Finset.univ.filter (fun e => orderedRectBondSrc e = x ∨ orderedRectBondDst e = x)).card ≤ 4 := by
  classical
  let D : Finset (OrderedRectBond n h) :=
    Finset.univ.filter (fun e => orderedRectBondSrc e = x ∨ orderedRectBondDst e = x)
  let tag (e : OrderedRectBond n h) : Bool × Bool :=
    (e.isLeft, decide (orderedRectBondSrc e = x))
  have hI (a b) (ha : a ∈ D) (hb : b ∈ D) (heq : tag a = tag b) : a = b := by
    have hs : orderedRectBondSrc a = x ↔ orderedRectBondSrc b = x := by
      have ht := congrArg Prod.snd heq
      exact decide_eq_decide.mp ht
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    rcases a with (⟨u,v⟩|⟨u,v⟩) <;> rcases b with (⟨p,q⟩|⟨p,q⟩)
    · have he : u = p ∧ v = q := by
        by_cases hu : orderedRectBondSrc (.inl (u,v) : OrderedRectBond n h) = x
        · have H := hu.trans (hs.mp hu).symm
          change (u.castSucc,v) = (p.castSucc,q) at H
          exact ⟨Fin.ext (congrArg (fun z : OrderedRectSite n h => z.1.val) H),congrArg Prod.snd H⟩
        · have H := (ha'.resolve_left hu).trans (hb'.resolve_left (mt hs.mpr hu)).symm
          change (u.succ,v) = (p.succ,q) at H
          refine ⟨Fin.ext ?_,congrArg Prod.snd H⟩
          have h' := congrArg (fun z : OrderedRectSite n h => z.1.val) H
          change u.val+1 = p.val+1 at h'
          omega
      exact congrArg Sum.inl (Prod.ext he.1 he.2)
    · exact Bool.noConfusion (congrArg Prod.fst heq)
    · exact Bool.noConfusion (congrArg Prod.fst heq)
    · have he : u = p ∧ v = q := by
        by_cases hu : orderedRectBondSrc (.inr (u,v) : OrderedRectBond n h) = x
        · have H := hu.trans (hs.mp hu).symm
          change (u,v.castSucc) = (p,q.castSucc) at H
          exact ⟨congrArg Prod.fst H,Fin.ext (congrArg (fun z : OrderedRectSite n h => z.2.val) H)⟩
        · have H := (ha'.resolve_left hu).trans (hb'.resolve_left (mt hs.mpr hu)).symm
          change (u,v.succ) = (p,q.succ) at H
          refine ⟨congrArg Prod.fst H,Fin.ext ?_⟩
          have h' := congrArg (fun z : OrderedRectSite n h => z.2.val) H
          change v.val+1 = q.val+1 at h'
          omega
      exact congrArg Sum.inr (Prod.ext he.1 he.2)
  have ht : D.card ≤ (Finset.univ : Finset (Bool × Bool)).card :=
    Finset.card_le_card_of_injOn tag (fun _ _ => Finset.mem_univ _) (by
      intro a ha b hb he
      exact hI a b ha hb he)
  simpa [D,Fintype.card_prod] using ht

theorem orderedRectFaceIncident_budget {n h : ℕ} (J : OrderedRectBond n h → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hJ : ∀ e, J e ≤ K) (x : OrderedRectSite n h) :
    ∑ e ∈ Finset.univ.filter (fun e => orderedRectBondSrc e = x ∨ orderedRectBondDst e = x), J e ≤ 4*K := by
  classical
  have h := orderedRectFaceIncident_card_le x
  calc
    _ ≤ ∑ _e ∈ Finset.univ.filter (fun e => orderedRectBondSrc e = x ∨ orderedRectBondDst e = x), K :=
      Finset.sum_le_sum (fun e _ => hJ e)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hK

end TFIMCKG
