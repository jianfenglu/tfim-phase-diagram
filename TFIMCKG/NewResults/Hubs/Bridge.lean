module

public import TFIMCKG.NewResults.Flags.Steps
public import TFIMCKG.NewResults.Groups.Retain

/-!
# Connecting to one retained vertex through a retained hub

Appendix J.3.5, L5034–5042. Fix any retained root. A retained pair
touches both the root and the vertex to be connected. One trial
promotes its internal contact and these two incidences together.
All three rods have witnesses in that pair, even when one endpoint
of the desired connection belongs to the pair.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {R V : Type} [Fintype V] {visit : V → R → Prop} {rod : V → V → R}
    {m : ℕ} {Δ : ℝ} {s : ℕ → ℝ} {E H : V → V → Prop}
    (D : ContactData m Δ s visit rod E H) {T : Finset V} {v u x y : V}

include D

theorem ContactData.touch_member (h : H x y) (v : V) :
    ∃ a ∈ ({x,y} : Finset V), shareRod visit a v := by
  rcases (D.hub _ _ h).2 v with h | h
  · exact ⟨x,mem_insert_self _ _,h⟩
  exact ⟨y,by simp,h⟩

theorem ContactData.bridge (hv : v ∈ T) (hu : u ∈ T)
    (h : H x y) (hx : x ∈ T) (hy : y ∈ T) :
    ∃ A : Finset R, A.Nonempty ∧ A.card ≤ 3 ∧
      (∀ r ∈ A, (∃ a ∈ ({x,y} : Finset V), visit a r) ∧
        ((univ.filter fun a => visit a r).card:ℝ) ≤ Δ) ∧
      ∀ ω, orderedFKAllValue A true ω → RodJoin visit T ω v u := by
  obtain ⟨a,ha,hav⟩ := D.touch_member h v
  obtain ⟨b,hb,hbu⟩ := D.touch_member h u
  have hxy := (D.edge x y (D.hub _ _ h).1).2
  let A : Finset R := {rod x y,rod a v,rod b u}
  have ht : ({x,y}:Finset V) ⊆ T := insert_subset hx (singleton_subset_iff.mpr hy)
  refine ⟨A,insert_nonempty _ _,(card_insert_le _ _).trans ?_,?_,?_⟩
  · exact (Nat.add_le_add_right (card_insert_le _ _) _).trans (by simp)
  · intro r hr
    simp only [A,mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨⟨x,mem_insert_self _ _,(D.chosen _ _ hxy).1⟩,D.load _ _⟩
    · exact ⟨⟨a,ha,(D.chosen _ _ hav).1⟩,D.load _ _⟩
    exact ⟨⟨b,hb,(D.chosen _ _ hbu).1⟩,D.load _ _⟩
  intro ω hr
  have he := D.join hx hy hxy (hr _ (mem_insert_self _ _))
  have he' (z) (hz : z ∈ ({x,y}:Finset V)) : RodJoin visit T ω x z := by
    rcases mem_insert.mp hz with rfl | hz
    · exact RodJoin.refl _
    exact (mem_singleton.mp hz).symm ▸ he
  have ha' := D.join (ht ha) hv hav (hr _ (by simp [A]))
  have hb' := D.join (ht hb) hu hbu (hr _ (by simp [A]))
  exact ((he' a ha).trans ha').symm.trans ((he' b hb).trans hb')

theorem ContactData.join_via_hubs [Fintype R] {p r : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hΔ : 0 < Δ)
    {M : Finset (V × V)} (hh : ∀ e ∈ M, H e.1 e.2)
    (hd : (M : Set (V × V)).PairwiseDisjoint (fun e => ({e.1,e.2} : Finset V)))
    (hn : r ≤ ((retainedPairs M T).card:ℝ)) (hv : v ∈ T) (hu : u ∈ T) :
    1 - Real.exp (-(p^3/3)*r/Δ) ≤ flagMass p (fun ω => RodJoin visit T ω v u) := by
  have he (e) (he : e ∈ retainedPairs M T) := D.bridge hv hu
    (hh e (mem_retainedPairs.mp he).1) (mem_retainedPairs.mp he).2.1 (mem_retainedPairs.mp he).2.2
  choose! A hn₀ hs hr hf using he
  refine (flag_success_mono hp.1 hΔ hn).trans (flagMass_ge_of_groups
    (B := fun e => ({e.1,e.2}:Finset V)) (visit := visit)
    hp hΔ hn₀ hs ?_ (fun e he i hi => (hr e he i hi).1) ?_ hf)
  · exact fun _ ha _ hb => hd (retainedPairs_subset ha) (retainedPairs_subset hb)
  intro i hi
  obtain ⟨e,he,hi⟩ := mem_biUnion.mp hi
  exact (hr e he _ hi).2

end TFIMCKG
