module
public import TFIMCKG.OrderedAnnulusMeasuredDeath
public import TFIMCKG.OrderedAnnulusNestedDrop

/-! Exactly one inward spatial bond can leave a noncorner rod.
The counted bridge-window mass therefore charges each frontier
site once, as in the manuscript's V_i. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
set_option maxHeartbeats 1100000

private theorem orderedAnnulus_neighbour_coords {N H : ℕ}
    (x y : OrderedRectSite N H) (h : orderedRectForward x y ∨ orderedRectForward y x) :
    (x.2.val=y.2.val ∧ (x.1.val+1=y.1.val ∨ y.1.val+1=x.1.val)) ∨
    (x.1.val=y.1.val ∧ (x.2.val+1=y.2.val ∨ y.2.val+1=x.2.val)) := by
  rcases h with (⟨h₁,h₂⟩|⟨h₁,h₂⟩)|(⟨h₁,h₂⟩|⟨h₁,h₂⟩)
  · exact Or.inr ⟨congrArg Fin.val h₁,Or.inl h₂⟩
  · exact Or.inl ⟨congrArg Fin.val h₁,Or.inl h₂⟩
  · exact Or.inr ⟨(congrArg Fin.val h₁).symm,Or.inr h₂⟩
  · exact Or.inl ⟨(congrArg Fin.val h₁).symm,Or.inr h₂⟩

private theorem orderedAnnulus_inward_oneD_unique
    (c j x y z : ℕ) (hX : max (x-c) (c-x)=j)
    (hy : max (y-c) (c-y)<j) (hz : max (z-c) (c-z)<j)
    (hxy : x+1=y ∨ y+1=x) (hxz : x+1=z ∨ z+1=x) : y=z := by
  by_cases h : c≤x
  · have hX' : x-c=j := by omega
    have hy' : y-c<j := (max_lt_iff.mp hy).1
    have hz' : z-c<j := (max_lt_iff.mp hz).1
    omega
  · have hX' : c-x=j := by omega
    have hy' : c-y<j := (max_lt_iff.mp hy).2
    have hz' : c-z<j := (max_lt_iff.mp hz).2
    omega

theorem orderedAnnulus_inward_site_unique {N H : ℕ}
    (c : ℕ × ℕ) (j : ℕ) (x y z : OrderedRectSite N H)
    (hX : orderedAnnulusNoncorner c j x)
    (hY : orderedAnnulusSiteRadius c y<j) (hZ : orderedAnnulusSiteRadius c z<j)
    (hxy : orderedRectForward x y ∨ orderedRectForward y x)
    (hxz : orderedRectForward x z ∨ orderedRectForward z x) : y=z := by
  unfold orderedAnnulusSiteRadius at hY hZ
  have hy := max_lt_iff.mp hY
  have hz := max_lt_iff.mp hZ
  have h1 := orderedAnnulus_neighbour_coords x y hxy
  have h2 := orderedAnnulus_neighbour_coords x z hxz
  unfold orderedAnnulusNoncorner at hX
  rcases hX with ⟨hr,hf⟩|⟨hr,hf⟩
  · have h1' := h1.resolve_right (fun ⟨he,_⟩ => by
      have hh := hy.1
      rw [← he,hr] at hh
      exact (Nat.lt_irrefl _ hh).elim)
    have h2' := h2.resolve_right (fun ⟨he,_⟩ => by
      have hh := hz.1
      rw [← he,hr] at hh
      exact (Nat.lt_irrefl _ hh).elim)
    apply Prod.ext
    · exact Fin.ext (orderedAnnulus_inward_oneD_unique c.1 j _ _ _ hr hy.1 hz.1 h1'.2 h2'.2)
    · exact Fin.ext (h1'.1.symm.trans h2'.1)
  · have h1' := h1.resolve_left (fun ⟨he,_⟩ => by
      have hh := hy.2
      rw [← he,hr] at hh
      exact (Nat.lt_irrefl _ hh).elim)
    have h2' := h2.resolve_left (fun ⟨he,_⟩ => by
      have hh := hz.2
      rw [← he,hr] at hh
      exact (Nat.lt_irrefl _ hh).elim)
    apply Prod.ext
    · exact Fin.ext (h1'.1.symm.trans h2'.1)
    · exact Fin.ext (orderedAnnulus_inward_oneD_unique c.2 j _ _ _ hr hy.2 hz.2 h1'.2 h2'.2)

def orderedAnnulusBondCrosses {N H : ℕ} (c : ℕ × ℕ) (j : ℕ)
    (e : OrderedRectBond N H) : Prop :=
  let x := orderedRectBondSrc e
  let y := orderedRectBondDst e
  (j≤orderedAnnulusSiteRadius c x ∧ orderedAnnulusSiteRadius c y<j) ∨
  (j≤orderedAnnulusSiteRadius c y ∧ orderedAnnulusSiteRadius c x<j)

private theorem orderedRectBond_endpoints_injective {N H : ℕ} (e f : OrderedRectBond N H)
    (h : (orderedRectBondSrc e=orderedRectBondSrc f ∧ orderedRectBondDst e=orderedRectBondDst f) ∨
      (orderedRectBondSrc e=orderedRectBondDst f ∧ orderedRectBondDst e=orderedRectBondSrc f)) :
    e=f := by
  have he := orderedRectBond_forward e
  have hf := orderedRectBond_forward f
  rcases h with ⟨hs,hd⟩|⟨hs,hd⟩
  · rcases e with ⟨x,y⟩|⟨x,y⟩ <;> rcases f with ⟨u,v⟩|⟨u,v⟩
    all_goals
      have h₁ := congrArg (fun z : OrderedRectSite N H => z.1.val) hs
      have h₂ := congrArg (fun z : OrderedRectSite N H => z.2.val) hs
      have h₃ := congrArg (fun z : OrderedRectSite N H => z.1.val) hd
      have h₄ := congrArg (fun z : OrderedRectSite N H => z.2.val) hd
      simp only [orderedRectBondSrc,orderedRectBondDst,Fin.val_castSucc,Fin.val_succ] at h₁ h₂ h₃ h₄
    · exact congrArg Sum.inl (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
    · omega
    · omega
    · exact congrArg Sum.inr (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
  · rw [hs,hd] at he
    unfold orderedRectForward at he hf
    rcases he with ⟨a,b⟩|⟨a,b⟩ <;> rcases hf with ⟨u,v⟩|⟨u,v⟩ <;>
      have ha := congrArg Fin.val a <;> have hu := congrArg Fin.val u <;> omega

theorem orderedAnnulus_inward_bond_unique {N H : ℕ}
    (c : ℕ × ℕ) (j : ℕ) (x : OrderedRectSite N H) (hX : orderedAnnulusNoncorner c j x)
    (e f : OrderedRectBond N H) (he : orderedAnnulusBondCrosses c j e)
    (hf : orderedAnnulusBondCrosses c j f)
    (hE : orderedAnnulusCrossOrigin orderedRectBondSrc orderedRectBondDst
      (fun u => j≤orderedAnnulusSiteRadius c u) e=x)
    (hF : orderedAnnulusCrossOrigin orderedRectBondSrc orderedRectBondDst
      (fun u => j≤orderedAnnulusSiteRadius c u) f=x) :
    e=f := by
  unfold orderedAnnulusBondCrosses at he hf
  unfold orderedAnnulusCrossOrigin at hE hF
  have h1 := orderedRectBond_forward e
  have h2 := orderedRectBond_forward f
  rcases he with ⟨he₁,he₂⟩|⟨he₁,he₂⟩ <;> rcases hf with ⟨hf₁,hf₂⟩|⟨hf₁,hf₂⟩
  · rw [ite_eq_left he₁] at hE
    rw [ite_eq_left hf₁] at hF
    rw [hE] at h1
    rw [hF] at h2
    exact orderedRectBond_endpoints_injective e f (Or.inl ⟨hE.trans hF.symm,
      orderedAnnulus_inward_site_unique c j x _ _ hX he₂ hf₂ (.inl h1) (.inl h2)⟩)
  · rw [ite_eq_left he₁] at hE
    rw [ite_eq_right (Nat.not_le_of_lt hf₂)] at hF
    rw [hE] at h1
    rw [hF] at h2
    exact orderedRectBond_endpoints_injective e f (Or.inr ⟨hE.trans hF.symm,
      orderedAnnulus_inward_site_unique c j x _ _ hX he₂ hf₂ (.inl h1) (.inr h2)⟩)
  · rw [ite_eq_right (Nat.not_le_of_lt he₂)] at hE
    rw [ite_eq_left hf₁] at hF
    rw [hE] at h1
    rw [hF] at h2
    exact orderedRectBond_endpoints_injective e f (Or.inr ⟨
      orderedAnnulus_inward_site_unique c j x _ _ hX he₂ hf₂ (.inr h1) (.inl h2),
      hE.trans hF.symm⟩)
  · rw [ite_eq_right (Nat.not_le_of_lt he₂)] at hE
    rw [ite_eq_right (Nat.not_le_of_lt hf₂)] at hF
    rw [hE] at h1
    rw [hF] at h2
    exact orderedRectBond_endpoints_injective e f (Or.inl ⟨
      orderedAnnulus_inward_site_unique c j x _ _ hX he₂ hf₂ (.inr h1) (.inr h2),
      hE.trans hF.symm⟩)

end TFIMCKG
