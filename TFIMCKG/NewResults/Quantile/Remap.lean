module

public import TFIMCKG.NewResults.Quantile.Anchor
public import TFIMCKG.NewResults.Quantile.Matching
public import TFIMCKG.NewResults.Quantile.Drop
public import TFIMCKG.NewResults.Quantile.Transport
public import TFIMCKG.NewResults.Quantile.Scales

/-!
# Remapping missing contacts to disjoint hubs

Appendix J.2.5, L4918–4938. The counting argument uses one permutation
of the shifts per anchor. Its exceptional set is allowed to depend on
both members of the pair. The hypothesis on the permutation is the
geometric input of J.3.2.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V Z : Type} [Fintype V] [Fintype Z]

/-- At least one in a million shifts will have the required alternative.
The constant in the matching size is independent of all parameters. -/
def contactAlternative (m : ℕ) (s : ℕ → ℝ) (E H : V → V → Prop) : Prop :=
  ((lowVertices m E).card : ℝ) < s 0 ∨
    ∃ i : ℕ, i < 3 ∧ ((lowVertices m E).card : ℝ) < s (i+1) ∧
      ∃ M : Finset (V × V), (∀ e ∈ M, H e.1 e.2) ∧
        (M : Set (V × V)).PairwiseDisjoint (fun e => ({e.1,e.2} : Finset V)) ∧
        s i / 8000000 ≤ M.card

variable (color : V → Bool) {m : ℕ} (E H : Z → V → V → Prop)

theorem color_card_bounds
    (hsize : ∀ b, m ≤ (univ.filter fun v => color v = b).card ∧
      (univ.filter fun v => color v = b).card ≤ 2*m) :
    m ≤ Fintype.card V ∧ Fintype.card V ≤ 4*m := by
  have he := card_filter_add_card_filter_not (s := univ) (p := fun v => color v = false)
  simp only [Bool.not_eq_false,card_univ] at he
  have hf := hsize false
  have ht := hsize true
  omega

/-- A fixed positive fraction of high-degree anchors at the new shift. -/
theorem remapped_hub_degree [Nonempty V] [Nonempty Z]
    (hm : 0 < m)
    (hsize : ∀ b, m ≤ (univ.filter fun v => color v = b).card ∧
      (univ.filter fun v => color v = b).card ≤ 2*m)
    (hsym : ∀ z x y, E z x y → E z y x)
    (σ : V → Equiv.Perm Z) (bad : V → Finset Z)
    (hbad : ∀ v, 1000000 * (bad v).card ≤ Fintype.card Z)
    (hmap : ∀ v z, z ∉ bad v → ∀ u, color v ≠ color u → ¬ E z v u → H (σ v z) v u)
    {s t : ℝ}
    (hs : Fintype.card Z ≤ 20000 * (highLoadShifts (fun z => (lowVertices m (E z)).card) s).card)
    (hd : 100 * (highLoadShifts (fun z => (lowVertices m (E z)).card) t).card ≤
      (highLoadShifts (fun z => (lowVertices m (E z)).card) s).card) :
    Fintype.card Z ≤ 1000000 * (univ.filter fun z =>
      ((lowVertices m (E z)).card : ℝ) < t ∧ Fintype.card V ≤ 1000000 *
        (univ.filter fun v => s/8 ≤ ((crossNeighbors (H z) v).card : ℝ)).card).card := by
  let L z := (lowVertices m (E z)).card
  let src (z) := univ.filter fun v => L z ≤ 8 * (missedLow color m (E z) v).card
  let tgt (z) := univ.filter fun v => s/8 ≤ ((crossNeighbors (H z) v).card : ℝ)
  have hsrc (z) (_ : z ∈ highLoadShifts L s) :=
    card_anchors_ge color hm hsize (hsym z)
  have hp (z) (hz : z ∈ highLoadShifts L s) (v) (hv : v ∈ src z)
      (he : z ∉ bad v) : v ∈ tgt (σ v z) := by
    have hsub : missedLow color m (E z) v ⊆ crossNeighbors (H (σ v z)) v := by
      intro u hu
      obtain ⟨-,h₁,h₂⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_univ _,hmap v z he u h₁ h₂⟩
    have hi := ((mem_filter.mp hv).2.trans (Nat.mul_le_mul_left 8 (card_le_card hsub)))
    refine mem_filter.mpr ⟨mem_univ _,(div_le_iff₀' (by norm_num : (0:ℝ)<8)).mpr ?_⟩
    exact (mem_highLoadShifts.mp hz).trans (by exact_mod_cast hi)
  have hu := many_target_shifts (highLoadShifts L s) (highLoadShifts L t) src tgt σ bad
    hs hd hsrc hbad hp
  simpa only [mem_highLoadShifts,not_le,L,tgt] using hu

theorem many_contact_alternatives [Nonempty Z] (hm : 0 < m)
    (hsize : ∀ b, m ≤ (univ.filter fun v => color v = b).card ∧
      (univ.filter fun v => color v = b).card ≤ 2*m)
    (hsym : ∀ z x y, E z x y → E z y x) (hne : ∀ z x y, H z x y → x ≠ y)
    (σ : V → Equiv.Perm Z) (bad : V → Finset Z)
    (hbad : ∀ v, 1000000 * (bad v).card ≤ Fintype.card Z)
    (hmap : ∀ v z, z ∉ bad v → ∀ u, color v ≠ color u → ¬ E z v u → H (σ v z) v u)
    {C : ℝ} {k : ℕ} (hk : 1 < k) (hm' : (m:ℝ) ≤ Real.exp (C*k)) :
    Fintype.card Z ≤ 1000000 * (univ.filter fun z =>
      contactAlternative m (contactScale C k) (E z) (H z)).card := by
  let s := contactScale C k
  let L z := (lowVertices m (E z)).card
  obtain ⟨hmv,hv⟩ := color_card_bounds color hsize
  have : Nonempty V := Fintype.card_pos_iff.mp (hm.trans_le hmv)
  by_cases h₀ : Fintype.card Z ≤ 2 * (highLoadShifts L (s 0)).card
  · have hL (z) : L z ≤ 4*m := (card_le_univ _).trans hv
    have h₃ : (4:ℝ)*m < s 3 := by
      change 4*(m:ℝ) < 5*Real.exp (C*k)
      linarith only [hm',Real.exp_pos (C*k)]
    obtain ⟨i,hi,-,hd,hs,ht⟩ := first_highLoad_drop L hL h₃ h₀
    have htarget := remapped_hub_degree color E H hm hsize hsym σ bad hbad hmap hs hd
    refine htarget.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro z hz
    obtain ⟨hz',hl,hdegree⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hz',.inr ⟨i,hi,hl,?_⟩⟩
    have hh : (1/1000000:ℝ) * Fintype.card V ≤
        ((univ.filter fun v => s i/8 ≤ ((crossNeighbors (H z) v).card : ℝ)).card : ℝ) := by
      rw [one_div,inv_mul_le_iff₀ (by norm_num : (0:ℝ)<1000000)]
      exact_mod_cast hdegree
    obtain ⟨M,he,hu,hM⟩ := exists_cross_matching (hne z) hh
    refine ⟨M,he,hu,le_trans (le_min ?_ ?_) hM⟩
    · change s i / 8000000 ≤ s i / 8 / 2
      linarith only [show 0 < s i from contactScale_pos C hk i]
    · have hmvr : (m : ℝ) ≤ Fintype.card V := by exact_mod_cast hmv
      change s i / 8000000 ≤ 1 / 1000000 * (Fintype.card V : ℝ) / 2
      linarith only [ht,hmvr]
  · have he := card_filter_add_card_filter_not (s := univ) (p := fun z => s 0 ≤ (L z : ℝ))
    rw [card_univ] at he
    have ht : Fintype.card Z ≤ 1000000 * (univ.filter fun z => ¬s 0 ≤ (L z : ℝ)).card := by
      unfold highLoadShifts at h₀
      omega
    refine ht.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,.inl (lt_of_not_ge (mem_filter.mp hz).2)⟩

/-- An exceptional fraction at most one in a million divided by the
number of vertices, per pair, suffices. At fixed aspect the common
size cap makes this a fixed positive tolerance. -/
theorem many_contact_alternatives_of_pairs [Nonempty Z] (hm : 0 < m)
    (hsize : ∀ b, m ≤ (univ.filter fun v => color v = b).card ∧
      (univ.filter fun v => color v = b).card ≤ 2*m)
    (hsym : ∀ z x y, E z x y → E z y x) (hne : ∀ z x y, H z x y → x ≠ y)
    (σ : V → Equiv.Perm Z) (bad : V → V → Finset Z)
    (hbad : ∀ v u, 1000000 * Fintype.card V * (bad v u).card ≤ Fintype.card Z)
    (hmap : ∀ v u z, z ∉ bad v u → color v ≠ color u → ¬ E z v u → H (σ v z) v u)
    {C : ℝ} {k : ℕ} (hk : 1 < k) (hm' : (m:ℝ) ≤ Real.exp (C*k)) :
    Fintype.card Z ≤ 1000000 * (univ.filter fun z =>
      contactAlternative m (contactScale C k) (E z) (H z)).card := by
  refine many_contact_alternatives color E H hm hsize hsym hne σ
    (fun v => univ.biUnion (bad v)) ?_ ?_ hk hm'
  · intro v
    have hv := (hm.trans_le (color_card_bounds color hsize).1)
    have hs := sum_le_sum (s := univ) (fun u _ => hbad v u)
    rw [← mul_sum,sum_const,smul_eq_mul,card_univ,mul_comm 1000000,mul_assoc] at hs
    exact (Nat.mul_le_mul_left 1000000 card_biUnion_le).trans (Nat.le_of_mul_le_mul_left hs hv)
  · intro v z hz u
    exact hmap v u z (fun hu => hz (mem_biUnion.mpr ⟨u,mem_univ _,hu⟩))

theorem card_contact_alternatives_sdiff {s : ℕ → ℝ}
    (h : Fintype.card Z ≤ 1000000 * (univ.filter fun z =>
      contactAlternative m s (E z) (H z)).card)
    (D : Finset Z) (hd : 2000000 * D.card ≤ Fintype.card Z) :
    Fintype.card Z ≤ 2000000 * ((univ.filter fun z =>
      contactAlternative m s (E z) (H z)) \ D).card := by
  have hs := card_le_card_sdiff_add_card (s := univ.filter fun z =>
    contactAlternative m s (E z) (H z)) (t := D)
  omega

end TFIMCKG
