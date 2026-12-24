module
public import TFIMCKG.OrderedAnnulusFirstHit

/-! Active labels are actual FK cluster classes on the currently
exposed edge graph. Old labels map to new labels by the canonical
quotient collapse; first crossing proves predecessor surjectivity
and that a no-inward-bond success truly kills its label. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {E V : Type*} [Fintype V]

omit [Fintype V] in
theorem orderedAnnulusRegionMask_le (s d : E → V) (R : V → Prop) (a : E → Bool) :
    orderedAnnulusRegionMask s d R a ≤ a := by
  intro e
  unfold orderedAnnulusRegionMask
  cases a e <;> simp

omit [Fintype V] in
def orderedAnnulusCollapse (s d : E → V) (R : V → Prop) (a : E → Bool) :
    Quotient (fkClusterSetoid s d (orderedAnnulusRegionMask s d R a)) →
      Quotient (fkClusterSetoid s d a) :=
  Quotient.map id (fun _ _ h => fkIntrinsicConnected_mono (orderedAnnulusRegionMask_le s d R a) h)

def orderedAnnulusActiveLabels (s d : E → V) (a : E → Bool) (Source Front : V → Prop) :
    Finset (Quotient (fkClusterSetoid s d a)) :=
  (Finset.univ.filter (fun x => Source x ∧ ∃ y, Front y ∧ fkIntrinsicConnected s d a x y)).image
    (fun x => Quotient.mk (fkClusterSetoid s d a) x)

theorem orderedAnnulusActiveLabels_mem (s d : E → V) (a : E → Bool) (Source Front : V → Prop)
    (k : Quotient (fkClusterSetoid s d a)) :
    k ∈ orderedAnnulusActiveLabels s d a Source Front ↔
      ∃ x y, Source x ∧ Front y ∧ fkIntrinsicConnected s d a x y ∧
        Quotient.mk (fkClusterSetoid s d a) x=k := by
  unfold orderedAnnulusActiveLabels
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hs,y,hf,hp⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨x,y,hs,hf,hp,rfl⟩
  · rintro ⟨x,y,hs,hf,hp,hk⟩
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,y,hf,hp⟩,hk⟩

theorem orderedAnnulusActiveLabels_predecessor (s d : E → V) (R : V → Prop) (a : E → Bool)
    (Source FrontOld FrontNew : V → Prop)
    (hS : ∀ x, Source x → R x)
    (hF : ∀ x, FrontNew x → ¬ R x)
    (hCross : ∀ e u v, a e = true → R u → ¬R v →
      ((s e = u ∧ d e = v) ∨ (d e = u ∧ s e = v)) → FrontOld u) :
    orderedAnnulusActiveLabels s d a Source FrontNew ⊆
      (orderedAnnulusActiveLabels s d (orderedAnnulusRegionMask s d R a) Source FrontOld).image
        (orderedAnnulusCollapse s d R a) := by
  intro k hk
  obtain ⟨x,y,hx,hy,hPath,rfl⟩ := (orderedAnnulusActiveLabels_mem s d a Source FrontNew k).mp hk
  obtain ⟨e,u,v,he,hu,hv,hDir,hP⟩ :=
    orderedFKIntrinsic_first_crossing s d R a (hS x hx) (hF y hy) hPath
  apply Finset.mem_image.mpr
  let k' := Quotient.mk (fkClusterSetoid s d (orderedAnnulusRegionMask s d R a)) x
  refine ⟨k',?_,rfl⟩
  exact (orderedAnnulusActiveLabels_mem s d (orderedAnnulusRegionMask s d R a) Source FrontOld k').mpr
    ⟨x,u,hx,hCross e u v he hu hv hDir,hP,rfl⟩

theorem orderedAnnulusActiveLabels_dies (s d : E → V) (R : V → Prop) (a : E → Bool)
    (Source FrontNew : V → Prop) (x : V) (hx : R x)
    (hF : ∀ x, FrontNew x → ¬R x)
    (hDead : ∀ e u v, R u → ¬R v →
      ((s e = u ∧ d e = v) ∨ (d e = u ∧ s e = v)) →
      fkIntrinsicConnected s d (orderedAnnulusRegionMask s d R a) x u → a e = false) :
    orderedAnnulusCollapse s d R a
        (Quotient.mk (fkClusterSetoid s d (orderedAnnulusRegionMask s d R a)) x) ∉
      orderedAnnulusActiveLabels s d a Source FrontNew := by
  intro ha
  obtain ⟨y,z,hy,hz,hPath,heq⟩ := (orderedAnnulusActiveLabels_mem s d a Source FrontNew _).mp ha
  have heq' : Quotient.mk (fkClusterSetoid s d a) y = Quotient.mk (fkClusterSetoid s d a) x := heq
  have hxy : fkIntrinsicConnected s d a x y := Quotient.exact heq'.symm
  obtain ⟨e,u,v,he,hu,hv,hDir,hP⟩ := orderedFKIntrinsic_first_crossing s d R a hx (hF z hz)
    (Relation.EqvGen.trans _ _ _ hxy hPath)
  have he' := hDead e u v hu hv hDir hP
  rw [he'] at he
  contradiction

end TFIMCKG
