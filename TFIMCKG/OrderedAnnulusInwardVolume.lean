module
public import TFIMCKG.OrderedAnnulusInwardUnique
public import TFIMCKG.OrderedAnnulusFrontierCard

/-! The old-to-new bridge enumeration has exactly one summand for
each noncorner exposed site, accounting for the same literal V_i
used by both the p2 and p3 branches. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 850000

private theorem orderedAnnulus_inward_oneD {N : ℕ} (c j : ℕ) (hc : c≤N) (hj : 0<j)
    (x : Fin (N+1)) (h : max (x.val-c) (c-x.val)=j) :
    ∃ y : Fin (N+1), max (y.val-c) (c-y.val)<j ∧
      (x.val+1=y.val ∨ y.val+1=x.val) := by
  by_cases hxc : c≤x.val
  · have hx : 0<x.val := by omega
    let y : Fin (N+1) := ⟨x.val-1,by have := x.isLt; omega⟩
    refine ⟨y,?_,Or.inr ?_⟩ <;> unfold y <;> dsimp only <;> omega
  · let y : Fin (N+1) := ⟨x.val+1,by omega⟩
    refine ⟨y,?_,Or.inl rfl⟩
    change max (x.val+1-c) (c-(x.val+1))<j
    omega

theorem orderedAnnulus_inward_site_exists {N H : ℕ} (c : ℕ × ℕ) (j : ℕ)
    (hc₁ : c.1≤N) (hc₂ : c.2≤H) (hj : 0<j)
    (x : OrderedRectSite N H) (hx : orderedAnnulusNoncorner c j x) :
    ∃ y : OrderedRectSite N H, orderedAnnulusSiteRadius c y<j ∧
      (orderedRectForward x y ∨ orderedRectForward y x) := by
  rcases hx with ⟨hX,hY⟩|⟨hY,hX⟩
  · obtain ⟨u,hu,hu'⟩ := orderedAnnulus_inward_oneD c.1 j hc₁ hj x.1 hX
    refine ⟨(u,x.2),max_lt hu hY,?_⟩
    rcases hu' with h|h
    · exact Or.inl (Or.inr ⟨rfl,h⟩)
    · exact Or.inr (Or.inr ⟨rfl,h⟩)
  · obtain ⟨u,hu,hu'⟩ := orderedAnnulus_inward_oneD c.2 j hc₂ hj x.2 hY
    refine ⟨(x.1,u),max_lt hX hu,?_⟩
    rcases hu' with h|h
    · exact Or.inl (Or.inl ⟨rfl,h⟩)
    · exact Or.inr (Or.inl ⟨rfl,h⟩)

private theorem orderedAnnulus_mem_crossBonds_volume {E V : Type*} [Fintype E]
    (s d : E → V) (R : V → Prop) (e : E) :
    e∈orderedAnnulusCrossBonds s d R ↔ (R (s e) ∧ ¬R (d e)) ∨ (R (d e) ∧ ¬R (s e)) := by
  simp only [orderedAnnulusCrossBonds,Finset.mem_filter,Finset.mem_univ,true_and]

theorem orderedAnnulus_inward_cross_origin {N H : ℕ} (c : ℕ × ℕ) (j : ℕ)
    (e : OrderedRectBond N H)
    (he : e ∈ orderedAnnulusCrossBonds orderedRectBondSrc orderedRectBondDst
      (fun z => j≤orderedAnnulusSiteRadius c z)) :
    orderedAnnulusCrossOrigin orderedRectBondSrc orderedRectBondDst
      (fun z => j≤orderedAnnulusSiteRadius c z) e∈orderedAnnulusFrontierSites N H c j := by
  have h := (orderedAnnulus_mem_crossBonds_volume _ _ _ _).mp he
  unfold orderedAnnulusCrossOrigin
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases h with ⟨hs,hd⟩|⟨hd,hs⟩
  · rw [ite_eq_left hs]
    exact orderedAnnulus_square_cross_noncorner (M:=0) c j (.inl (e,0))
      (orderedRectBondSrc e,0) (orderedRectBondDst e,0) hs (Nat.lt_of_not_ge hd) (.inl ⟨rfl,rfl⟩)
  · rw [ite_eq_right hs]
    exact orderedAnnulus_square_cross_noncorner (M:=0) c j (.inl (e,0))
      (orderedRectBondDst e,0) (orderedRectBondSrc e,0) hd (Nat.lt_of_not_ge hs) (.inr ⟨rfl,rfl⟩)

theorem orderedAnnulus_inward_mass_exact {N H M : ℕ} {L : Type*}
    (c : ℕ × ℕ) (j : ℕ) (hc₁ : c.1≤N) (hc₂ : c.2≤H) (hj : 0<j)
    (label : OrderedRectSite N H × Fin (M+1) → L) (k : L) :
    let s := @orderedRectBondSrc N H
    let d := @orderedRectBondDst N H
    let R := fun z : OrderedRectSite N H => j≤orderedAnnulusSiteRadius c z
    orderedAnnulusContactLength M (orderedAnnulusCrossBonds s d R)
      (orderedAnnulusMeasuredDeathWindow M s d R label k) =
        ∑ z ∈ orderedAnnulusFrontierSites N H c j, orderedAnnulusClockVolume M label z k := by
  dsimp only
  let s := @orderedRectBondSrc N H
  let d := @orderedRectBondDst N H
  let R := fun z : OrderedRectSite N H => j≤orderedAnnulusSiteRadius c z
  let B := orderedAnnulusCrossBonds s d R
  let F := orderedAnnulusFrontierSites N H c j
  let f := orderedAnnulusCrossOrigin s d R
  unfold orderedAnnulusContactLength
  change (∑ e∈B, orderedAnnulusClockVolume M label (f e) k) =
    ∑ z∈F, orderedAnnulusClockVolume M label z k
  have hTo (e : OrderedRectBond N H) (he : e∈B) : f e∈F :=
    orderedAnnulus_inward_cross_origin c j e he
  have hInject : ∀ e∈B, ∀ f'∈B, f e=f f' → e=f' := by
    intro e he f' hf hEq
    have he' := (orderedAnnulus_mem_crossBonds_volume s d R e).mp he
    have hf' := (orderedAnnulus_mem_crossBonds_volume s d R f').mp hf
    apply orderedAnnulus_inward_bond_unique c j (f e) ((Finset.mem_filter.mp (hTo e he)).2)
      e f' ?_ ?_ rfl hEq.symm
    · exact he'.elim (fun h => .inl ⟨h.1,Nat.lt_of_not_ge h.2⟩) (fun h => .inr ⟨h.1,Nat.lt_of_not_ge h.2⟩)
    · exact hf'.elim (fun h => .inl ⟨h.1,Nat.lt_of_not_ge h.2⟩) (fun h => .inr ⟨h.1,Nat.lt_of_not_ge h.2⟩)
  have hSurj : ∀ z∈F, ∃ e∈B, f e=z := by
    intro z hz
    have hz' : R z := (orderedAnnulusFrontierSites_radius hz).ge
    obtain ⟨x,hx,hDir⟩ := orderedAnnulus_inward_site_exists c j hc₁ hc₂ hj z ((Finset.mem_filter.mp hz).2)
    rcases hDir with h|h
    · obtain ⟨e,he,hd⟩ := orderedRectForward_has_bond h
      have he' : R (s e) := by change R (orderedRectBondSrc e); rw [he]; exact hz'
      have hd' : ¬R (d e) := by change ¬R (orderedRectBondDst e); rw [hd]; exact Nat.not_le_of_lt hx
      exact ⟨e,(orderedAnnulus_mem_crossBonds_volume s d R e).mpr (.inl ⟨he',hd'⟩),
        (show f e=s e from ite_eq_left he').trans he⟩
    · obtain ⟨e,he,hd⟩ := orderedRectForward_has_bond h
      have he' : ¬R (s e) := by change ¬R (orderedRectBondSrc e); rw [he]; exact Nat.not_le_of_lt hx
      have hd' : R (d e) := by change R (orderedRectBondDst e); rw [hd]; exact hz'
      exact ⟨e,(orderedAnnulus_mem_crossBonds_volume s d R e).mpr (.inr ⟨hd',he'⟩),
        (show f e=d e from ite_eq_right he').trans hd⟩
  apply Finset.sum_bij (fun e _ => f e) hTo
  · intro e he f' hf heq
    exact hInject e he f' hf heq
  · intro z hz
    obtain ⟨e,he,hEq⟩ := hSurj z hz
    exact ⟨e,he,hEq⟩
  · intros
    rfl

end TFIMCKG
