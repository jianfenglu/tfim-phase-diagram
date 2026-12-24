module
public import TFIMCKG.OrderedInsetPhysicalBondIndex
public import TFIMCKG.OrderedTrotterSupMetric
public import TFIMCKG.OrderedFKNeighborClosedCost
public import TFIMCKG.OrderedNeighborActualFit

/-! The two true whole blocks behind one oriented board edge.
The common finite comparison box is centered at its lower/left
anchor in the original periodic mesh, not at a separate reference law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedPhysicalAnchorCoord {L n : ℕ} (b o : ℕ) (i : OrderedRectBond n n)
    (hb : 0<b) (h : o+b*(n+1)≤L) : Site L :=
  (⟨o+b*(orderedRectBondSrc i).1.val,by
      have h₀ := (orderedRectBondSrc i).1.isLt
      have h₁ : o+b*(orderedRectBondSrc i).1.val< L :=
        (Nat.add_lt_add_left ((Nat.mul_lt_mul_left hb).mpr h₀) _).trans_le h
      exact h₁⟩,
    ⟨o+b*(orderedRectBondSrc i).2.val,by
      have h₀ := (orderedRectBondSrc i).2.isLt
      have h₁ : o+b*(orderedRectBondSrc i).2.val< L :=
        (Nat.add_lt_add_left ((Nat.mul_lt_mul_left hb).mpr h₀) _).trans_le h
      exact h₁⟩)

theorem orderedMeasuredBlock_card_exact
    (L b q o : ℕ) (hFit : o+b*q≤L) (x : Site q) :
    (orderedMeasuredBlock L b q o x).card=b^2 := by
  let a := o+b*x.1.val
  let c := o+b*x.2.val
  have ha : a+b≤L := by
    have h := Nat.mul_le_mul_left b x.1.isLt
    have he : a+b=o+b*(x.1.val+1) := by unfold a; ring
    rw [he]
    exact (Nat.add_le_add_left h _).trans hFit
  have hc : c+b≤L := by
    have h := Nat.mul_le_mul_left b x.2.isLt
    have he : c+b=o+b*(x.2.val+1) := by unfold c; ring
    rw [he]
    exact (Nat.add_le_add_left h _).trans hFit
  let f : (Fin b×Fin b) ↪ Site L :=
    ⟨fun z=> (⟨a+z.1.val,by have := z.1.isLt; omega⟩,
               ⟨c+z.2.val,by have := z.2.isLt; omega⟩),fun u v h=>by
      have h₁ := congrArg (fun z : Site L=>z.1.val) h
      have h₂ := congrArg (fun z : Site L=>z.2.val) h
      change a+u.1.val=a+v.1.val at h₁
      change c+u.2.val=c+v.2.val at h₂
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  have hf : Finset.univ.map f=orderedMeasuredBlock L b q o x := by
    ext z
    rw [Finset.mem_map]
    have he : o+b*(x.1.val+1)=a+b := by unfold a; ring
    have he' : o+b*(x.2.val+1)=c+b := by unfold c; ring
    change (∃ t, t∈(Finset.univ : Finset (Fin b×Fin b)) ∧ f t=z) ↔
      z∈(Finset.univ.filter fun y : Site L=>a≤y.1.val∧y.1.val<o+b*(x.1.val+1)∧
        c≤y.2.val∧y.2.val<o+b*(x.2.val+1))
    simp only [Finset.mem_univ,true_and,Finset.mem_filter,he,he']
    constructor
    · rintro ⟨t,rfl⟩
      have ht₁:=t.1.isLt
      have ht₂:=t.2.isLt
      change a≤a+t.1.val ∧ a+t.1.val<a+b ∧ c≤c+t.2.val ∧ c+t.2.val<c+b
      omega
    · rintro ⟨ha₁,ha₂,hc₁,hc₂⟩
      refine ⟨(⟨z.1.val-a,by omega⟩,⟨z.2.val-c,by omega⟩),?_⟩
      apply Prod.ext <;> apply Fin.ext
      · change a+(z.1.val-a)=z.1.val; omega
      · change c+(z.2.val-c)=z.2.val; omega
  rw [←hf,Finset.card_map,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]

theorem orderedPhysicalAnchor_near_block {L n : ℕ} (b o M : ℕ) (hb : 0<b)
    (h : o+b*(n+1)≤L) (i : OrderedRectBond n n) (t : Bool) (x : Site L)
    (hx : x∈orderedMeasuredBlock L b (n+1) o (if t then orderedRectBondDst i else orderedRectBondSrc i)) :
    orderedTrotterSupMetric .periodic (orderedPhysicalAnchorCoord b o i hb h,(0:Fin (M+1))) (x,0)≤2*b := by
  let k := orderedRectBondSrc i
  let u := if t then orderedRectBondDst i else k
  have h12 : k.1.val≤u.1.val ∧ u.1.val≤k.1.val+1 ∧
      k.2.val≤u.2.val ∧ u.2.val≤k.2.val+1 := by
    cases t
    · simp [u]
    · have hp := orderedRectBond_forward i
      change (k.1=(orderedRectBondDst i).1∧k.2.val+1=(orderedRectBondDst i).2.val)∨
        (k.2=(orderedRectBondDst i).2∧k.1.val+1=(orderedRectBondDst i).1.val) at hp
      change k.1.val≤(orderedRectBondDst i).1.val ∧ (orderedRectBondDst i).1.val≤k.1.val+1 ∧
        k.2.val≤(orderedRectBondDst i).2.val ∧ (orderedRectBondDst i).2.val≤k.2.val+1
      rcases hp with ⟨he,hp⟩|⟨he,hp⟩
      · have := congrArg Fin.val he
        omega
      · have := congrArg Fin.val he
        omega
  have hB := (Finset.mem_filter.mp hx).2
  change o+b*u.1.val≤x.1.val ∧ x.1.val<o+b*(u.1.val+1) ∧
    o+b*u.2.val≤x.2.val ∧ x.2.val<o+b*(u.2.val+1) at hB
  have hC (s v p : ℕ) (hsv : s≤v) (hvs : v≤s+1)
      (hv : o+b*v≤p ∧ p<o+b*(v+1)) : Nat.dist (o+b*s) p≤2*b := by
    have h₁ := Nat.mul_le_mul_left b hsv
    have h₂ := Nat.mul_le_mul_left b (Nat.succ_le_succ hvs)
    have he : b*(s+1+1)=b*s+2*b := by ring
    change b*(v+1)≤b*(s+1+1) at h₂
    unfold Nat.dist
    omega
  change max (min (Nat.dist (o+b*k.1.val) x.1.val) _) (min (Nat.dist (o+b*k.2.val) x.2.val) _)≤2*b
  exact max_le (le_trans (min_le_left _ _) (hC _ _ _ h12.1 h12.2.1 ⟨hB.1,hB.2.1⟩))
    (le_trans (min_le_left _ _) (hC _ _ _ h12.2.2.1 h12.2.2.2 hB.2.2))

def orderedPeriodicNeighborRegion (M L n b o A : ℕ) (hb : 0<b) (h : o+b*(n+1)≤L)
    (i : OrderedRectBond n n) : Set (FKTrotterVertex L M) :=
  {z | orderedTrotterSupMetric .periodic (orderedPhysicalAnchorCoord b o i hb h,0) z≤A*b}

end TFIMCKG
