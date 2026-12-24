module

public import TFIMCKG.NewResults.Slab.Bridge
public import TFIMCKG.NewResults.Slab.Local

/-!
# Same-column schedules on the periodic time mesh

For the local lower bound of Appendix L.1.2, p. 154, L5715–L5723,
choose the color of the second column after counting target times in
the two complementary arcs. The arc with enough targets gives a time
path on the first column. The other arc supplies the internal bridge.
-/

@[expose] public section
namespace TFIMCKG

variable {L M r : ℕ} {b : Boundary} {i j : Site L} {K g : ℝ}
  {u : Fin (M+1) → ℝ} {T : Finset (Fin (M+1))}

/-- Color the clockwise arc `(t,w]` by `h` and its complement by the opposite color. -/
def slabArcColor (h : Bool) (t w k : Fin (M+1)) : Bool :=
  if k ∈ slabArc t w then h else !h

private theorem slabLocalSum_ge_of_arc_targets (e : ↥(bonds L b))
    (he : SlabEnds e i j) (hij : i ≠ j) (hM : M+1 = 8*r) (hr : 0 < r)
    (hg : 0 < g) (hK : 0 < K) (hu : ∀ t, u t ∈ Set.Icc (K/2) K)
    (c : SpinConfig (FKTrotterVertex L M)) (h : Bool) {a z t w : Fin (M+1)}
    (hp : (t,w) ∈ slabArcPairs r a z) (hT : r ≤ (T ∩ slabArc t w).card) :
    (r : ℝ) * (Real.exp (-2*g) * slabBridgeFloor K g) ≤
      slabLocalSum i j (slabCycleCoupling (b := b) g u) T
        (slabPaint i j c (slabArcColor h t w, fun _ => !h)) h (i,a) (i,z) := by
  let A : Set (FKTrotterVertex L M) := (slabExterior i j)ᶜ
  let J : FKTrotterEdge L M b → ℝ := slabCycleCoupling g u
  let I := simonInsideWeight fkTrotterSrc fkTrotterDst A J
  let p := slabPaint i j c (slabArcColor h t w, fun _ => !h)
  let F (k : Fin (M+1)) := replicaMatch fkTrotterSrc fkTrotterDst I p h (i,a) (i,z) (i,k) (j,k)
  have hJ : ∀ e, 0 ≤ J e :=
    slabCycleCoupling_nonneg hg (fun k => (half_pos hK).le.trans (hu k).1)
  have hI : ∀ e, 0 ≤ I e := simonInsideWeight_nonneg _ _ _ hJ
  have hAi (k) : (i,k) ∈ A := fun ha => ha.1 rfl
  have ht (k) : trotterTemporalIsing (g / ((M+1 : ℕ) : ℝ)) ≤ I (.inr (i,k)) := by
    unfold I
    rw [simonInsideWeight, fkTrotterSrc, fkTrotterDst, ite_eq_left ⟨hAi k, hAi (k+1)⟩]
    exact le_rfl
  obtain ⟨ha, hz, _, hcard⟩ := mem_slabArcPairs.mp hp
  have htw : t ≠ w := ne_of_mem_slabArcPairs hp
  have hpath := exp_neg_two_mul_le_replicaPair_of_time_path i hg hI ht p h (slabArc t w)
    (fun k hk => by simp only [p, slabPaint_left, slabArcColor, ite_eq_left hk])
    (fun R hR hs _ hx _ hy => slabArc_connected R hR hs hx hy) a ha
  have hbridge := slabBridgeFloor_le_replicaPair e he hij hM hr hg hK hu p (!h)
    (slabArc t w)ᶜ hcard
    (fun k hk => by
      simp only [p, slabPaint_left, slabArcColor, ite_eq_right (Finset.mem_compl.mp hk)])
    (fun k => slabPaint_right hij c _ k)
    (fun R hR hs _ hx _ hy => slabArc_compl_connected htw R hR
      (fun k hk hk' => hs k (Finset.mem_compl.mpr hk) (Finset.mem_compl.mpr hk'))
      (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy))
    z (Finset.mem_compl.mpr hz)
  change _ ≤ ∑ k ∈ T, F k
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (show T ∩ slabArc t w ⊆ T from Finset.inter_subset_left)
    (fun _ _ _ => replicaMatch_nonneg _ _ hI _ _ _ _ _ _))
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT)
    (mul_nonneg (Real.exp_pos _).le (slabBridgeFloor_pos hK g).le)).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun k hk => ?_
  have h₁ := hpath k (Finset.mem_inter.mp hk).2
  have h₂ := hbridge k
  refine (mul_le_mul h₁ h₂ (slabBridgeFloor_pos hK g).le ((Real.exp_pos _).le.trans h₁)).trans ?_
  exact le_add_of_nonneg_right (mul_nonneg (replicaPair_mem_unit _ _ hI _ _ _ _).1
    (replicaPair_mem_unit _ _ hI _ _ _ _).1)

/-- A constant second column works for at least `r` selected times for each
ordered pair of cuts separating two contacts on the first column. -/
theorem exists_slabLocalSum_ge_of_mem_slabArcPairs (e : ↥(bonds L b))
    (he : SlabEnds e i j) (hij : i ≠ j) (hM : M+1 = 8*r) (hr : 0 < r)
    (hg : 0 < g) (hK : 0 < K) (hu : ∀ t, u t ∈ Set.Icc (K/2) K)
    (hT : 4*r ≤ T.card) (c : SpinConfig (FKTrotterVertex L M)) (h : Bool)
    {a z t w : Fin (M+1)} (hp : (t,w) ∈ slabArcPairs r a z) :
    ∃ h' : Bool, (r : ℝ) * (Real.exp (-2*g) * slabBridgeFloor K g) ≤
      slabLocalSum i j (slabCycleCoupling (b := b) g u) T
        (slabPaint i j c (slabArcColor h t w, fun _ => h')) h (i,a) (i,z) := by
  by_cases hin : r ≤ (T ∩ slabArc t w).card
  · exact ⟨!h, slabLocalSum_ge_of_arc_targets e he hij hM hr hg hK hu c h hp hin⟩
  have htw : t ≠ w := ne_of_mem_slabArcPairs hp
  have hout : r ≤ (T ∩ slabArc w t).card := by
    have hcount := Finset.card_inter_add_card_sdiff T (slabArc t w)
    rw [Finset.sdiff_eq_inter_compl, compl_slabArc htw] at hcount
    omega
  have hcolor : slabArcColor (!h) w t = slabArcColor h t w := by
    funext k
    simp only [slabArcColor, ← compl_slabArc htw, Finset.mem_compl, Bool.not_not, ite_not]
  refine ⟨h, (slabLocalSum_ge_of_arc_targets e he hij hM hr hg hK hu c (!h)
    (swap_mem_slabArcPairs hp) hout).trans_eq ?_⟩
  rw [hcolor, Bool.not_not]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [replicaMatch, Bool.not_not]
  exact (add_comm _ _).trans (congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _))

end TFIMCKG
