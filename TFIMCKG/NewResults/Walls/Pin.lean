module

public import TFIMCKG.NewResults.Walls.Order
public import TFIMCKG.NewResults.Blocks.Marginal
public import TFIMCKG.SpinTensorSplit

/-!
# A fixed exterior as a partition function on the overlap

Appendix K.4.1–2, L5648–5662. Pinning the complement of D introduces
a constant and a field on D. Full-array sums carry an extra factor
which is independent of the pinned spins.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

theorem blockPartition_ising (src dst : E → V) (J : E → ℝ) (h : V → ℝ)
    (D : Finset V) (p : SpinConfig V) :
    blockPartition (disorderedIsingWeight src dst J h) D p =
      (Fintype.card (SpinConfig (SpinOutside D)) : ℝ) *
        (Real.exp (disorderedPinnedConstant D src dst J h p) *
          ∑ s, disorderedIsingWeight (disorderedFreeSrc D src dst) (disorderedFreeDst D src dst)
            (fun e => J e.val) (disorderedPinnedField D src dst J h p) s) := by
  let G := disorderedIsingWeight src dst J h
  have hm (z : SpinConfig V) :
      D.piecewise z p = disorderedPinnedFill D p ((spinRegisterSplit D z).1) := by
    funext x
    by_cases hx : x ∈ D <;> simp [hx, disorderedPinnedFill,spinRegisterSplit,
      Equiv.piEquivPiSubtypeProd]
  have hu : blockPartition G D p =
      ∑ z : SpinConfig D × SpinConfig (SpinOutside D), G (disorderedPinnedFill D p z.1) :=
    Fintype.sum_equiv (spinRegisterSplit D) _ _ (fun z => congrArg G (hm z))
  rw [hu,Fintype.sum_prod_type_right]
  simp only [G,disorderedPinnedWeight_split, Finset.sum_const, Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum]

theorem log_blockPartition_ising (src dst : E → V) (J : E → ℝ) (h : V → ℝ)
    (D : Finset V) (p : SpinConfig V) :
    Real.log (blockPartition (disorderedIsingWeight src dst J h) D p) =
      Real.log (Fintype.card (SpinConfig (SpinOutside D)) : ℝ) +
        (disorderedPinnedConstant D src dst J h p +
          fieldLogZ (disorderedFreeSrc D src dst) (disorderedFreeDst D src dst)
            (fun e => J e.val) (disorderedPinnedField D src dst J h p)) := by
  rw [blockPartition_ising, Real.log_mul (by positivity) (mul_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ => disorderedIsingWeight_pos _ _ _ _ _)
      Finset.univ_nonempty)).ne', Real.log_mul (Real.exp_pos _).ne'
        (Finset.sum_pos (fun _ _ => disorderedIsingWeight_pos _ _ _ _ _) Finset.univ_nonempty).ne',
      Real.log_exp, fieldLogZ]

/-- The signed exterior profile is linear before imposing the ±1
constraint. This formulation lets us separate the two faces even when
they act at the same interior site. -/
def wallFlux (src dst : E → V) (J : E → ℝ) (D : Finset V) (t : V → ℝ) (x : D) :=
  ∑ e, if src e = x.val ∧ dst e ∉ D then J e * t (dst e)
    else if dst e = x.val ∧ src e ∉ D then J e * t (src e) else 0

variable (src dst : E → V) (J : E → ℝ) (D : Finset V)

section
omit [Fintype V]

theorem wallFlux_add (s t : V → ℝ) :
    wallFlux src dst J D (s + t) = wallFlux src dst J D s + wallFlux src dst J D t := by
  funext i
  rw [Pi.add_apply, wallFlux, wallFlux, wallFlux, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp [mul_add]

theorem wallFlux_neg (t : V → ℝ) :
    wallFlux src dst J D (-t) = -wallFlux src dst J D t := by
  funext i
  rw [Pi.neg_apply, wallFlux, wallFlux, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem wallFlux_mono (hJ : ∀ e, 0 ≤ J e) : Monotone (wallFlux src dst J D) := by
  intro s t hst i
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs <;> first | exact le_rfl | exact mul_le_mul_of_nonneg_left (hst _) (hJ e)

theorem disorderedPinnedField_eq_wallFlux (p : SpinConfig V) :
    disorderedPinnedField D src dst J 0 p = wallFlux src dst J D (spin ∘ p) := by
  funext x
  simp [disorderedPinnedField, wallFlux]

def wallFace (U : Finset V) : ↥D → ℝ := wallFlux src dst J D (U.piecewise 1 0)

def wallProfile (U : Finset V) (p : SpinConfig V) : ↥D → ℝ :=
  wallFlux src dst J D (U.piecewise (spin ∘ p) 0)

theorem wallFace_nonneg (hJ : ∀ e, 0 ≤ J e) (U : Finset V) :
    0 ≤ wallFace src dst J D U := by
  have he : wallFlux src dst J D 0 = 0 := by funext i; simp [wallFlux]
  rw [← he]
  apply wallFlux_mono _ _ _ _ hJ
  intro i
  by_cases hi : i ∈ U <;> simp [hi]

theorem wallProfile_bounds (hJ : ∀ e, 0 ≤ J e) (U : Finset V) (p : SpinConfig V) :
    wallProfile src dst J D U p ∈ Set.Icc (-wallFace src dst J D U) (wallFace src dst J D U) := by
  have hs (i : V) : spin (p i) ∈ Set.Icc (-1 : ℝ) 1 := by cases p i <;> norm_num [spin]
  unfold wallFace wallProfile
  rw [← wallFlux_neg]
  constructor <;> apply wallFlux_mono _ _ _ _ hJ <;> intro i
  · by_cases hi : i ∈ U <;> simp [hi,(hs i).1]
  · by_cases hi : i ∈ U <;> simp [hi,(hs i).2]

/-- The contribution from the fixed background outside both faces. -/
def wallBackground (U W : Finset V) (p : SpinConfig V) : ↥D → ℝ :=
  wallFlux src dst J D ((U ∪ W).piecewise 0 (spin ∘ p))

theorem wallBackground_eq {U W : Finset V} {p q : SpinConfig V}
    (he : ∀ x, x ∉ D → x ∉ U → x ∉ W → p x = q x) :
    wallBackground src dst J D U W p = wallBackground src dst J D U W q := by
  have h (x : V) (hx : x ∉ D) :
      (U ∪ W).piecewise (0 : V → ℝ) (spin ∘ p) x =
        (U ∪ W).piecewise 0 (spin ∘ q) x := by
    by_cases hi : x ∈ U ∪ W
    · simp [hi]
    have hi' := not_or.mp (mt Finset.mem_union.mpr hi)
    simp [hi,he x hx hi'.1 hi'.2]
  funext i
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with hj hj <;> first | rfl | rw [h _ hj.2]

theorem disorderedPinnedField_split {U W : Finset V} (hd : Disjoint U W)
    (p : SpinConfig V) :
    disorderedPinnedField D src dst J 0 p =
      wallBackground src dst J D U W p + wallProfile src dst J D U p +
        wallProfile src dst J D W p := by
  unfold wallBackground wallProfile
  rw [disorderedPinnedField_eq_wallFlux, ← wallFlux_add, ← wallFlux_add]
  congr 1
  funext i
  by_cases hi : i ∈ U
  · simp [hi,Finset.disjoint_left.mp hd hi]
  by_cases hw : i ∈ W <;> simp [hi,hw]

theorem wallProfile_congr {U : Finset V} {p q : SpinConfig V}
    (he : ∀ i ∈ U, p i = q i) :
    wallProfile src dst J D U p = wallProfile src dst J D U q :=
  congrArg (wallFlux src dst J D)
    (U.piecewise_congr (fun i hi => congrArg spin (he i hi)) (fun _ _ => rfl))

end

/-- Edges between the cores would add a direct interaction. When no
such edge exists, the four fully pinned contributions cancel. -/
theorem disorderedPinnedConstant_exchange {U W : Finset V}
    (hsep : ∀ e, (src e ∈ U → dst e ∉ W) ∧ (dst e ∈ U → src e ∉ W))
    {p q : SpinConfig V} (he : ∀ x, x ∉ D → x ∉ U → x ∉ W → p x = q x) :
    let C := disorderedPinnedConstant D src dst J 0
    C p + C q = C (U.piecewise q p) + C (U.piecewise p q) := by
  intro C
  simp only [C,disorderedPinnedConstant,Pi.zero_apply,zero_mul,ite_self,
    Finset.sum_const_zero,add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with h
  · by_cases hs : src e ∈ U <;> by_cases ht : dst e ∈ U
    · simp [hs,ht,add_comm]
    · simp [hs,ht,he _ h.2 ht ((hsep e).1 hs),add_comm]
    · simp [hs,ht,he _ h.1 hs ((hsep e).2 ht),add_comm]
    · simp [hs,ht]
  · rfl

end TFIMCKG
