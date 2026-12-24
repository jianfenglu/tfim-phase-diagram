module
public import TFIMCKG.SpinCutGeometry
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic

/-! # Uniform polynomial growth of the physical square and periodic lattice
A nearest-neighbor walk lifts coordinatewise to a walk on the integer lattice.
Taking its endpoints modulo the side length gives a uniform ball-size estimate
without assuming the radius is small relative to the period.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators
variable {L : ℕ}

private theorem mod_step_of_coordinateNeighbor (b : Boundary) {x y : Fin L}
    (h : coordinateNeighbor b x y = true) :
    ∃ k : ℤ, |k| ≤ 1 ∧ (x.val : ZMod L) + k = y.val := by
  have h' : (x.val : ZMod L)+1 = y.val ∨ (y.val : ZMod L)+1 = x.val := by
    cases b <;> simp only [coordinateNeighbor, decide_eq_true_eq] at h
    · rcases h with h|h
      · left; simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod L) h
      · right; simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod L) h
    · rcases h with h|h
      · left
        simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod L) h
      · right
        simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod L) h
  rcases h' with h|h
  · exact ⟨1,by norm_num,by simpa using h⟩
  · refine ⟨-1,by norm_num,?_⟩
    rw [← h]; simp

private theorem mod_step_of_adj (b : Boundary) {x y : Site L} (h : (tfimCutGraph L b).Adj x y) :
    ∃ k l : ℤ, |k| ≤ 1 ∧ |l| ≤ 1 ∧
      (x.1.val : ZMod L)+k=y.1.val ∧ (x.2.val : ZMod L)+l=y.2.val := by
  change adjacent b x y = true at h
  simp only [adjacent, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with ⟨e,d⟩ | ⟨e,d⟩
  · obtain ⟨l,hl,he⟩ := mod_step_of_coordinateNeighbor b d
    exact ⟨0,l,by norm_num,hl,by simp [e],he⟩
  · obtain ⟨k,hk,he⟩ := mod_step_of_coordinateNeighbor b d
    exact ⟨k,0,hk,by norm_num,he,by simp [e]⟩

theorem mod_shift_of_walk (b : Boundary) {x y : Site L} (w : (tfimCutGraph L b).Walk x y) :
    ∃ k l : ℤ, |k| ≤ (w.length:ℤ) ∧ |l| ≤ (w.length:ℤ) ∧
      (x.1.val : ZMod L)+k=y.1.val ∧ (x.2.val : ZMod L)+l=y.2.val := by
  induction w with
  | nil => exact ⟨0,0,by simp,by simp,by simp,by simp⟩
  | cons h p ih =>
    obtain ⟨k,l,hk,hl,hx,hy⟩ := mod_step_of_adj b h
    obtain ⟨k',l',hk',hl',hx',hy'⟩ := ih
    refine ⟨k+k',l+l',?_,?_,?_,?_⟩
    · simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [abs_add_le k k']
    · simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [abs_add_le l l']
    · rw [Int.cast_add, ← add_assoc, hx, hx']
    · rw [Int.cast_add, ← add_assoc, hy, hy']

/-- Both physical lattices are connected, including the one-site torus. -/
theorem tfimCutGraph_reachable (b : Boundary) (x y : Site L) : (tfimCutGraph L b).Reachable x y := by
  have hL : 0 < L := Nat.zero_lt_of_lt x.1.isLt
  let o : Fin L := ⟨0,hL⟩
  have hn {i j : Fin L} (h : i.val+1 = j.val) : coordinateNeighbor b i j = true := by
    cases b <;> simp only [coordinateNeighbor, decide_eq_true_eq]
    · exact Or.inl h
    · exact Or.inl (by rw [h, Nat.mod_eq_of_lt j.isLt])
  have hr (k : ℕ) (hk : k<L) (v : Fin L) :
      (tfimCutGraph L b).Reachable (o,v) (⟨k,hk⟩,v) ∧
      (tfimCutGraph L b).Reachable (v,o) (v,⟨k,hk⟩) := by
    induction k with
    | zero => exact ⟨.rfl,.rfl⟩
    | succ k ih =>
      have hlt : k < L := by omega
      obtain ⟨h1,h2⟩ := ih hlt
      let i : Fin L := ⟨k,hlt⟩
      let j : Fin L := ⟨k+1,hk⟩
      have hij : i ≠ j := fun he => Nat.ne_of_lt (Nat.lt_succ_self k) (congrArg Fin.val he)
      have hc : coordinateNeighbor b i j = true := hn rfl
      have ha : (tfimCutGraph L b).Adj (i,v) (j,v) := by change adjacent _ _ _ = true; simp [adjacent,hij,hc]
      have hb : (tfimCutGraph L b).Adj (v,i) (v,j) := by change adjacent _ _ _ = true; simp [adjacent,hij,hc]
      exact ⟨h1.trans ha.reachable,h2.trans hb.reachable⟩
  have ho (x : Site L) : (tfimCutGraph L b).Reachable (o,o) x :=
    ((hr x.1.val x.1.isLt o).1).trans ((hr x.2.val x.2.isLt x.1).2)
  exact (ho x).symm.trans (ho y)

/-- The capped radius ball used by the dynamical cut is exactly the open
integer graph metric ball. -/
theorem mem_spinLightConeBall_iff_dist (b : Boundary) (x y : Site L) (r : ℕ) :
    y ∈ spinLightConeBall b x r ↔ (tfimCutGraph L b).dist x y < r := by
  have hr := tfimCutGraph_reachable b x y
  have he := SimpleGraph.edist_ne_top_iff_reachable.mpr hr
  have hdist : (tfimCutGraph L b).edist x y = ((tfimCutGraph L b).dist x y : ℕ∞) :=
    (ENat.natCast_toNat he).symm
  rw [spinLightConeBall, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, cutCappedDist, hdist]
  by_cases h : r ≤ (tfimCutGraph L b).dist x y
  · rw [min_eq_left (show (r:ℕ∞) ≤ _ by exact_mod_cast h), ENat.toNat_natCast]
    omega
  · rw [min_eq_right (show _ ≤ (r:ℕ∞) by exact_mod_cast (le_of_not_ge h)), ENat.toNat_natCast]

/-- Number of spin sites in any physical ball, with a polynomial bound
independent of side length and boundary. -/
theorem card_spinLightConeBall_le_square (b : Boundary) (x : Site L) (r : ℕ) :
    (spinLightConeBall b x r).card ≤ (2*r+1)^2 := by
  let : NeZero L := ⟨(Nat.zero_lt_of_lt x.1.isLt).ne'⟩
  let I := Finset.Icc (-(r:ℤ)) (r:ℤ)
  let f (q : ℤ × ℤ) : Site L :=
    (⟨((x.1.val : ZMod L)+q.1).val, ZMod.val_lt _⟩,
     ⟨((x.2.val : ZMod L)+q.2).val, ZMod.val_lt _⟩)
  have hsub : spinLightConeBall b x r ⊆ (I ×ˢ I).image f := by
    intro y hy
    have hd := (mem_spinLightConeBall_iff_dist b x y r).mp hy
    obtain ⟨p,hp⟩ := (tfimCutGraph_reachable b x y).exists_walk_length_eq_dist
    obtain ⟨k,l,hk,hl,h1,h2⟩ := mod_shift_of_walk b p
    rw [hp] at hk hl
    have hk' : |k| ≤ (r:ℤ) := hk.trans (by exact_mod_cast hd.le)
    have hl' : |l| ≤ (r:ℤ) := hl.trans (by exact_mod_cast hd.le)
    refine Finset.mem_image.mpr ⟨(k,l),Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp hk'),Finset.mem_Icc.mpr (abs_le.mp hl')⟩,?_⟩
    exact Prod.ext (Fin.ext (by simp [f,h1,ZMod.val_natCast_of_lt y.1.isLt]))
      (Fin.ext (by simp [f,h2,ZMod.val_natCast_of_lt y.2.isLt]))
  have hcard : I.card = 2*r+1 := by rw [show I.card = _ from Int.card_Icc _ _]; omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_product,hcard,pow_two]))


/-- Exponential summability of the true spatial graph distance, uniformly over
all finite volumes, sites, and either boundary convention. -/
theorem spinGraph_exp_sum_uniform (a : ℝ) (ha : 0 < a) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (L : ℕ) (b : Boundary) (x : Site L),
      (∑ y : Site L, Real.exp (-a*((tfimCutGraph L b).dist x y:ℝ))) ≤ S := by
  let F := fun k : ℕ => (2*(k:ℝ)+3)^2*Real.exp (-a*(k:ℝ))
  have hsum : Summable F := by
    have h := (((Real.summable_pow_mul_exp_neg_nat_mul 2 ha).mul_left 4).add
      ((Real.summable_pow_mul_exp_neg_nat_mul 1 ha).mul_left 12)).add
      ((Real.summable_pow_mul_exp_neg_nat_mul 0 ha).mul_left 9)
    exact h.congr (fun n => by dsimp [F]; ring)
  refine ⟨∑' k, F k,tsum_nonneg (fun _ => by dsimp [F]; positivity),?_⟩
  intro L b x
  let d := (tfimCutGraph L b).dist x
  let I := Finset.univ.image d
  have hm : ∀ i ∈ Finset.univ, d i ∈ I := fun i hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ k ∈ I, F k := by
      apply Finset.sum_le_sum
      intro k _
      have hc : (Finset.univ.filter (fun y : Site L => d y = k)).card ≤ (2*(k+1)+1)^2 := by
        apply (Finset.card_le_card _).trans (card_spinLightConeBall_le_square b x (k+1))
        intro y hy
        apply (mem_spinLightConeBall_iff_dist b x y _).mpr
        exact (Finset.mem_filter.mp hy).2.trans_lt (Nat.lt_succ_self _)
      calc
        _ = ∑ _y ∈ Finset.univ.filter (fun y : Site L => d y = k), Real.exp (-a*(k:ℝ)) :=
          Finset.sum_congr rfl (fun y hy => by change Real.exp (-a*(d y:ℝ)) = _; rw [(Finset.mem_filter.mp hy).2])
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2*(k+1)+1:ℕ)^2:ℝ) * Real.exp (-a*(k:ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.exp_pos _).le
        _ = F k := by dsimp [F]; push_cast; ring
    _ ≤ _ := hsum.sum_le_tsum I (fun _ _ => by dsimp [F]; positivity)
end TFIMCKG
