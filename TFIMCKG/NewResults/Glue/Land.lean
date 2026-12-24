module

public import TFIMCKG.NewResults.Glue.Restore

/-!
# Landing on a refreshed rod

Appendix J.7.3, pp. 132–133, L5244–5250. The last departure from
the site gives one usable continuation after *all* visits to that
site have been removed. One bit orders it before the branch.
A branch entering from outside the smaller mask contributes no
extra bridge in that mask.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Glue
open scoped Classical

variable {E V R : Type} (s d : E → V) (π : V → R) (rank : V → ℕ)
  (U W : E → Bool) (φ : R → Bool) (Y D : Set V) (x : V) (z : R)

/-- A new canonical route through the whole site. Off the site every
visited point belonged to the original component of the start. -/
def Repaired : Prop :=
  ∃ C, Route s d π rank W φ Y D x C ∧ (∀ v, π v = z → v ∈ C) ∧
    ∀ v ∈ C, π v ≠ z → fkIntrinsicConnected s d U x v

variable {s d π rank U W φ Y D x z} {a y u v : V} {e f : E} {I : Set V}
  {L : Set E}

private theorem same_end (h : Step s d U u y e) (k : Step s d W x v e)
    (hu : π u ≠ z) (hy : π y = z) (hx : π x ≠ z) (_hv : π v = z) :
    x = u ∧ v = y := by
  rcases h.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases k.2 with ⟨h,k⟩ | ⟨h,k⟩ <;> grind

private theorem startOrBranch (hu : π u ≠ z) (hy : π y = z)
    (he : Step s d U u y e) (hL : ∀ j ∈ L, leads s d π U z j a)
    (hx : π x ≠ z) (hv : π v = z) (hk : Step s d W x v f)
    (hf : f ∈ insert e L) : (x = u ∧ v = y) ∨ x = a := by
  rcases hf with rfl | hf
  · exact .inl (same_end he hk hu hy hx hv)
  exact .inr (leads.unique ⟨hx,v,hv,hk⟩ (hL _ hf))

variable [Fintype V] [DecidableEq R]

theorem land (rank : V → ℕ) (φ : R → Bool)
    (hY : Rods π Y) (hd : ∀ v, π v = z → v ∈ D \ I)
    (hL : ∀ j ∈ L, leads s d π U z j a)
    (hui : u ∈ I) (hu : π u ≠ z) (hy : π y = z) (he : Step s d U u y e)
    (ht : To s d U (D \ I) y Y) :
    ∃ (G : Set E) (b : Bool), Good s d π U z G ∧ insert e L ⊆ G ∧
      ∀ W, Patch s d π U W z G →
        Incoming s d π U W z a D I Y y ∧
        Repaired s d π rank U W (Function.update φ z b) Y (D \ I) y z := by
  have hg : Good s d π U z (insert e L) := by
    rintro j (rfl | hj)
    · exact leads.good ⟨hu,y,hy,he⟩
    exact (hL _ hj).good
  by_cases hstop : y ∈ Y
  · refine ⟨insert e L,false,hg,Set.Subset.rfl,?_⟩
    intro W h
    constructor
    · intro j p q hp hq hk hn
      obtain ⟨rfl,rfl⟩ := (startOrBranch hu hy he hL hp hq hk (h.enter hp hq hk)).resolve_right hn
      exact Or.inl ⟨hui,rfl⟩
    refine ⟨_,.stop (hd y hy) hstop,?_,?_⟩
    · rw [h.rod hy hd]
      exact fun _ hv => hv
    rw [h.rod hy hd]
    exact fun _ hv hn => (hn hv).elim
  obtain ⟨t,ht,hyt⟩ := ht
  have hnt : t ∉ {v | π v = z} := fun h => hstop (hY ht (hy.trans (Eq.symm h)))
  obtain ⟨f,w,v,hw,hf,hv⟩ := hyt.last (H := {v | π v = z}) hy hnt
  have hlead : leads s d π U z f v := ⟨hv.left.2,w,hw.2,hf.symm⟩
  have hto : To s d U ((D \ I) \ {p | π p = z}) v Y := ⟨t,ht,hv⟩
  obtain ⟨b,hb⟩ := First.two rank v a
  refine ⟨insert f (insert e L),b,?_,Set.subset_insert ..,?_⟩
  · rintro j (rfl | hj)
    · exact hlead.good
    exact hg _ hj
  intro W h
  constructor
  · intro j p q hp hq hk hn
    rcases h.enter hp hq hk with rfl|hj
    · have hpv := leads.unique ⟨hp,q,hq,hk⟩ hlead
      exact Or.inr (hpv.symm ▸ hto.mono Set.sdiff_subset)
    obtain ⟨rfl,rfl⟩ := (startOrBranch hu hy he hL hp hq hk hj).resolve_right hn
    exact Or.inl ⟨hui,rfl⟩
  have hrod := h.rod hy hd
  have hoff : ∀ p ∈ (D \ I) \ {p | π p = z}, π p ≠ z := fun _ hp => hp.2
  have hwto := h.outside_to hoff hto
  have hn : First rank (Function.update φ z b (π y)) (next s d π W (D \ I) y Y) v := by
    rw [hy,Function.update_self]
    refine hb.restrict ?_ ?_
    · unfold next
      rw [hrod]
      exact ⟨⟨f,w,hw.2,(h.retain hv.left.2 hw.2 hf.symm (Set.mem_insert ..)).symm⟩,hwto⟩
    intro p hp
    unfold next at hp
    rw [hrod] at hp
    obtain ⟨⟨j,q,hq,hj⟩,ht'⟩ := hp
    have hp' := hoff p ht'.mem
    rcases h.enter hp' hq hj.symm with rfl|hj'
    · exact Or.inl (leads.unique ⟨hp',q,hq,hj.symm⟩ hlead)
    rcases startOrBranch hu hy he hL hp' hq hj.symm hj' with ⟨rfl,_⟩|ha
    · exact (ht'.mem.1.2 hui).elim
    exact Or.inr ha
  rw [← hrod] at hwto
  obtain ⟨C,hC⟩ := Route.exists rank (Function.update φ z b) hY hwto
  refine ⟨_,.more hstop hn hC,fun p hp => Or.inl (by rw [hrod]; exact hp),?_⟩
  intro p hp hp'
  rcases hp with hp|hp
  · exact (hp' ((interval_info hp).2.1.trans hy)).elim
  have hvc := (hC.visits hp).mono hC.inside
  rw [hrod] at hvc
  exact .trans _ _ _ (.trans _ _ _ hyt.connected hv.symm.connected)
    ((h.off hoff).mpr hvc).connected

end TFIMCKG.Glue
