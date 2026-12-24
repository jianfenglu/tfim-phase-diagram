module
public import TFIMCKG.OrderedFKCompareOrientation
public import TFIMCKG.CriticalSimonTorusEmbedding
public import TFIMCKG.OrderedTrotterSupMetric

/-! A genuine finite open square inside the original ambient open
Trotter graph. The construction uses natural-coordinate shifts,
not a periodic law or periodic nearest neighbors. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedOpenBoxSite {S L : ℕ} (a b : ℕ) (ha : a+S≤L) (hb : b+S≤L) : Site S↪Site L where
  toFun x := (⟨a+x.1.val,(Nat.add_lt_add_left x.1.isLt _).trans_le ha⟩,
    ⟨b+x.2.val,(Nat.add_lt_add_left x.2.isLt _).trans_le hb⟩)
  inj' x y h := by
    apply Prod.ext <;> apply Fin.ext
    · have he := congrArg (fun z : Site L=>z.1.val) h
      change a+x.1.val=a+y.1.val at he
      omega
    · have he := congrArg (fun z : Site L=>z.2.val) h
      change b+x.2.val=b+y.2.val at he
      omega

theorem orderedOpenBoxSite_range {S L : ℕ} (a b : ℕ) (ha : a+S≤L) (hb : b+S≤L) (x : Site L) :
    x∈Set.range (orderedOpenBoxSite a b ha hb)↔
      a≤x.1.val ∧ x.1.val<a+S ∧ b≤x.2.val ∧ x.2.val<b+S := by
  constructor
  · rintro ⟨y,rfl⟩
    have h1 := y.1.isLt
    have h2 := y.2.isLt
    change a≤a+y.1.val ∧ a+y.1.val<a+S ∧ b≤b+y.2.val ∧ b+y.2.val<b+S
    omega
  · intro h
    refine ⟨(⟨x.1.val-a,by omega⟩,⟨x.2.val-b,by omega⟩),?_⟩
    apply Prod.ext <;> apply Fin.ext
    · change a+(x.1.val-a)=x.1.val; omega
    · change b+(x.2.val-b)=x.2.val; omega

theorem orderedOpenBoxSite_adjacent {S L : ℕ} (a b : ℕ) (ha : a+S≤L) (hb : b+S≤L)
    (x y : Site S) :
    adjacent .free (orderedOpenBoxSite a b ha hb x) (orderedOpenBoxSite a b ha hb y)=
      adjacent .free x y := by
  let f := orderedOpenBoxSite a b ha hb
  apply Bool.eq_iff_iff.mpr
  simp only [adjacent,coordinateNeighbor,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  have hn : f x≠f y↔x≠y := not_congr f.injective.eq_iff
  have hX : (f x).1=(f y).1↔x.1=y.1 := by
    rw [Fin.ext_iff,Fin.ext_iff]
    change a+x.1.val=a+y.1.val↔x.1.val=y.1.val
    omega
  have hY : (f x).2=(f y).2↔x.2=y.2 := by
    rw [Fin.ext_iff,Fin.ext_iff]
    change b+x.2.val=b+y.2.val↔x.2.val=y.2.val
    omega
  have hs (c u v : ℕ) : c+u+1=c+v↔u+1=v := by omega
  change (f x≠f y ∧
    ((f x).1=(f y).1 ∧ (b+x.2.val+1=b+y.2.val ∨ b+y.2.val+1=b+x.2.val) ∨
     (f x).2=(f y).2 ∧ (a+x.1.val+1=a+y.1.val ∨ a+y.1.val+1=a+x.1.val)))↔_
  simp only [hn,hX,hY,hs]

theorem orderedOpenBox_bond_mem {L : ℕ} {x y : Site L} (h : adjacent .free x y=true) :
    ({x,y} : Finset (Site L))∈bonds L .free :=
  Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

def orderedOpenBoxBond {S L : ℕ} (a b : ℕ) (ha : a+S≤L) (hb : b+S≤L) :
    SpinSpatialBond S .free↪SpinSpatialBond L .free where
  toFun e := ⟨(e.val.map (orderedOpenBoxSite a b ha hb)),by
    rw [fkSpatialEdgePair_unordered e,Finset.map_insert,Finset.map_singleton]
    apply orderedOpenBox_bond_mem
    rw [orderedOpenBoxSite_adjacent]
    exact simonSpatial_adjacent_of_bond e⟩
  inj' e f h := by
    apply Subtype.ext
    exact (Finset.map_injective _) (congrArg Subtype.val h)

theorem orderedOpenBoxBond_incidence {S L : ℕ} (a b : ℕ) (ha : a+S≤L) (hb : b+S≤L)
    (e : SpinSpatialBond S .free) :
    let f := orderedOpenBoxSite a b ha hb
    let E := orderedOpenBoxBond a b ha hb e
    (f (spinSpatialSrc e)=spinSpatialSrc E ∧ f (spinSpatialDst e)=spinSpatialDst E)∨
      (f (spinSpatialSrc e)=spinSpatialDst E ∧ f (spinSpatialDst e)=spinSpatialSrc E) := by
  intro f E
  have hPair : ({f (spinSpatialSrc e),f (spinSpatialDst e)} : Finset (Site L))=
      {spinSpatialSrc E,spinSpatialDst E} := by
    have h : E.val=e.val.map f := rfl
    rw [fkSpatialEdgePair_unordered e,Finset.map_insert,Finset.map_singleton] at h
    exact h.symm.trans (fkSpatialEdgePair_unordered E)
  have hSrc : f (spinSpatialSrc e)=spinSpatialSrc E∨f (spinSpatialSrc e)=spinSpatialDst E := by
    have hm : f (spinSpatialSrc e) ∈ ({f (spinSpatialSrc e),f (spinSpatialDst e)} : Finset (Site L)) := by simp
    rwa [hPair,Finset.mem_insert,Finset.mem_singleton] at hm
  have hDst : f (spinSpatialDst e)=spinSpatialSrc E∨f (spinSpatialDst e)=spinSpatialDst E := by
    have hm : f (spinSpatialDst e) ∈ ({f (spinSpatialSrc e),f (spinSpatialDst e)} : Finset (Site L)) := by simp
    rwa [hPair,Finset.mem_insert,Finset.mem_singleton] at hm
  have hNe : f (spinSpatialSrc e)≠f (spinSpatialDst e) := by
    intro he
    have h := simonSpatial_adjacent_of_bond e
    rw [f.injective he] at h
    have : adjacent .free (spinSpatialDst e) (spinSpatialDst e)=false := by simp [adjacent]
    rw [this] at h
    contradiction
  rcases hSrc with hs|hs <;> rcases hDst with hd|hd
  · exact (hNe (hs.trans hd.symm)).elim
  · exact Or.inl ⟨hs,hd⟩
  · exact Or.inr ⟨hs,hd⟩
  · exact (hNe (hs.trans hd.symm)).elim

theorem orderedOpenBoxBond_range {S L : ℕ} (a b : ℕ) (ha : a+S≤L) (hb : b+S≤L)
    (p : SpinSpatialBond L .free) :
    p∈Set.range (orderedOpenBoxBond a b ha hb)↔
      spinSpatialSrc p∈Set.range (orderedOpenBoxSite a b ha hb) ∧
      spinSpatialDst p∈Set.range (orderedOpenBoxSite a b ha hb) := by
  constructor
  · rintro ⟨e,rfl⟩
    rcases orderedOpenBoxBond_incidence a b ha hb e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩
    · exact ⟨⟨_,h₂⟩,⟨_,h₁⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have hA := simonSpatial_adjacent_of_bond p
    rw [←hx,←hy,orderedOpenBoxSite_adjacent] at hA
    let e : SpinSpatialBond S .free := ⟨{x,y},orderedOpenBox_bond_mem hA⟩
    refine ⟨e,Subtype.ext ?_⟩
    change ({x,y} : Finset (Site S)).map (orderedOpenBoxSite a b ha hb)=p.val
    rw [Finset.map_insert,Finset.map_singleton,hx,hy]
    exact (fkSpatialEdgePair_unordered p).symm

end TFIMCKG
