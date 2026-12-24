module

public import TFIMCKG.NewResults.Blocks.Rate
public import TFIMCKG.SpinCutSupport

/-!
# Leaf estimates uniform in the time mesh

Interchanging two copies of an entire set of rods preserves all
temporal interactions. Only spatial bonds across the cut contribute.
This gives bounded costs at the terminal blocks of Appendix K.4.2
(L5674), including small tori and the one-site square.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L M : ℕ} {b : Boundary} {K g : ℝ}

/-- Spatial contribution to the exponent from all slices of a single bond. -/
def rodBondAction (K : ℝ) (e : ↥(bonds L b)) (z : Site L → SlabTrace M) :=
  ∑ t : Fin (M+1), K / (↑(M+1 : ℕ) : ℝ) * spin (z (spinSpatialSrc e) t) *
    spin (z (spinSpatialDst e) t)

/-- Temporal contribution to the exponent at one site. -/
def rodTimeAction (g : ℝ) (p : SlabTrace M) :=
  ∑ t : Fin (M+1), trotterTemporalIsing (g / (↑(M+1 : ℕ) : ℝ)) *
    spin (p t) * spin (p (t+1))

theorem rodGridWeight_eq_exp (b : Boundary) (K g : ℝ) (z : Site L → SlabTrace M) :
    rodGridWeight L b K g M z = Real.exp
      ((∑ e : ↥(bonds L b), rodBondAction K e z) + ∑ i, rodTimeAction g (z i)) := by
  rw [rodGridWeight,fkSpinWeight,← Real.exp_sum,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

theorem abs_rodBondAction_le (hK : 0 ≤ K) (e : ↥(bonds L b))
    (z : Site L → SlabTrace M) : |rodBondAction K e z| ≤ K := by
  have hs (r : Bool) : |spin r| = 1 := by cases r <;> norm_num [spin]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [abs_mul,hs,abs_div,abs_of_nonneg hK,Nat.abs_cast,mul_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

private theorem rodBondAction_exchange (hK : 0 ≤ K) (e : ↥(bonds L b))
    (S : Finset (Site L)) (x y : Site L → SlabTrace M) :
    rodBondAction K e x + rodBondAction K e y -
      (rodBondAction K e (S.piecewise y x) + rodBondAction K e (S.piecewise x y)) ≤
        if e.val ∈ spinCrossingBonds (bonds L b) S then 4*K else 0 := by
  split
  · have h (z : Site L → SlabTrace M) := abs_le.mp (abs_rodBondAction_le hK e z)
    linarith only [h x,h y,h (S.piecewise x y),h (S.piecewise y x)]
  next he =>
    have hu : e.val ⊆ S ∨ e.val ⊆ Sᶜ := by
      simpa [spinCrossingBonds,e.property,or_iff_not_imp_left] using he
    rw [fkSpatialEdgePair_unordered e] at hu
    have hx : spinSpatialSrc e ∈ {(fkSpatialEdgePair e).1,(fkSpatialEdgePair e).2} :=
      Finset.mem_insert_self _ _
    have hy : spinSpatialDst e ∈ {(fkSpatialEdgePair e).1,(fkSpatialEdgePair e).2} :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases hu with h | h
    · simp [rodBondAction,h hx,h hy,add_comm]
    · simp [rodBondAction,Finset.mem_compl.mp (h hx),Finset.mem_compl.mp (h hy)]

/-- Uniform two-copy exchange estimate, including periodic boundary bonds. -/
theorem rodGridWeight_exchange (b : Boundary) (hK : 0 ≤ K) (g : ℝ)
    (S : Finset (Site L)) (x y : Site L → SlabTrace M) :
    rodGridWeight L b K g M x * rodGridWeight L b K g M y ≤
      Real.exp ((spinCrossingBonds (bonds L b) S).card * (4*K)) *
        rodGridWeight L b K g M (S.piecewise y x) *
        rodGridWeight L b K g M (S.piecewise x y) := by
  let X := S.piecewise y x
  let Y := S.piecewise x y
  let A (p : Site L → SlabTrace M) := ∑ e : ↥(bonds L b), rodBondAction K e p
  let B (p : Site L → SlabTrace M) := ∑ i, rodTimeAction g (p i)
  let T := spinCrossingBonds (bonds L b) S
  have he : B x + B y = B X + B Y := by
    simp only [B, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [X,Y,hi,add_comm]
  have hs : A x + A y - (A X + A Y) ≤ T.card * (4*K) := by
    simp only [A, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun e _ => rodBondAction_exchange hK e S x y).trans_eq ?_
    rw [← Finset.sum_subtype (bonds L b) (fun _ => Iff.rfl)
      (fun e => if e ∈ T then 4*K else 0), ← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
    have hsub : T ⊆ bonds L b := fun _ h =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hsub]
  simp only [rodGridWeight_eq_exp,← Real.exp_add,Real.exp_le_exp]
  change A x + B x + (A y + B y) ≤ T.card * (4*K) + (A X + B X) + (A Y + B Y)
  linarith only [hs,he]

theorem rodGridWeight_singleton (b : Boundary) (hK : 0 ≤ K) (g : ℝ)
    (i : Site L) (x y : Site L → SlabTrace M) :
    rodGridWeight L b K g M x * rodGridWeight L b K g M y ≤
      Real.exp (16*K) *
        rodGridWeight L b K g M (({i} : Finset _).piecewise y x) *
        rodGridWeight L b K g M (({i} : Finset _).piecewise x y) := by
  have h : spinCrossingBonds (bonds L b) {i} ⊆ disorderedTouchedBonds b {i} := by
    intro e he
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h₁).1, fun h => h₂ ?_⟩
    exact fun j hj => Finset.mem_compl.mpr (Finset.disjoint_left.mp h hj)
  have hv : ((spinCrossingBonds (bonds L b) {i}).card : ℝ) ≤ 4 := by
    exact_mod_cast (Finset.card_le_card h).trans
      ((card_disorderedTouchedBonds_le b {i}).trans (by simp))
  refine (rodGridWeight_exchange b hK g {i} x y).trans ?_
  apply mul_le_mul_of_nonneg_right _ (rodGridWeight_pos _ _ _ _).le
  apply mul_le_mul_of_nonneg_right _ (rodGridWeight_pos _ _ _ _).le
  rw [Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 4*K)).trans_eq (by ring)

/-- A bounded number of sites costs a fixed factor, even with a fixed
arbitrary background along each side of the block. -/
theorem rodGridWeight_leaf (b : Boundary) (hK : 0 ≤ K) (g : ℝ) (S : Finset (Site L)) :
    BlockPoincare (rodGridWeight L b K g M) S ((12 * Real.exp (16*K))^S.card) :=
  blockPoincare_of_exchange (rodGridWeight_pos b K g)
    (Real.one_le_exp (by positivity)) (rodGridWeight_singleton b hK g) S

end TFIMCKG
