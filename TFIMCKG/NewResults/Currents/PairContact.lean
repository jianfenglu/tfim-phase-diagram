module

public import TFIMCKG.NewResults.Currents.Span

/-!
# Unit winding cycles and contact between parity graphs

Appendix I.2.2, I.3.2 and I.6.1, L4556, L4606–4608 and L4753. Cycles
with unit winding coordinates suffice to derive the full intersection
pairing. The same rod test works between two components of different
parity graphs as well as within one graph.
-/

public section
namespace TFIMCKG.SpatialGrid

open scoped Classical

variable {R : Type} [Fintype R] {H : SpatialGrid R}

/-- The binary intersection pairing is alternating. Lift the face equation to
natural numbers and compare the two carries. Each edge occurs once on each
side after summation over the grid. -/
theorem Flat.cup_self {a : R ⊕ R → ZMod 2} (ha : H.Flat a) :
    H.cup a a = 0 := by
  have carry : ∀ w x y z : ZMod 2, w + x + y + z = 0 →
      w.val + x.val + 2 * (y * z).val = y.val + z.val + 2 * (w * x).val := by decide
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset R) = Finset.univ)
    (fun r _ => carry _ _ _ _ (ha r))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [Equiv.sum_comp H.X (fun r => (a (.inr r)).val),
    Equiv.sum_comp H.Y (fun r => (a (.inl r)).val)] at h
  have hh : (∑ r, (a (.inl r) * a (.inr (H.X r))).val) =
      ∑ r, (a (.inr r) * a (.inl (H.Y r))).val := by omega
  have hz := congrArg (fun n : ℕ => (n : ZMod 2)) hh
  simp only [Nat.cast_sum, ZMod.natCast_zmod_val] at hz
  rw [cup, Finset.sum_add_distrib, hz, ZModModule.add_self]

/-- Two flat seam labels form a period basis exactly when spatial cycles
realize the two unit vectors of binary winding coordinates. -/
theorem periods_iff_unit_cycles [Nonempty R] (p q : R ⊕ R → Bool) :
    H.Periods p q ↔ H.Flat (binaryBit ∘ p) ∧ H.Flat (binaryBit ∘ q) ∧
      (∃ F, binaryIncidence src H.dst F = 0 ∧ flux F p = 1 ∧ flux F q = 0) ∧
      (∃ D, binaryIncidence src H.dst D = 0 ∧ flux D p = 0 ∧ flux D q = 1) := by
  constructor
  · intro hp
    have cycle (a : R ⊕ R → ZMod 2) (ha : H.Flat a) :
        ∃ F, binaryIncidence src H.dst F = 0 ∧ ∀ u, flux F u = H.cup a (binaryBit ∘ u) := by
      let F := a ∘ H.dualEdge.symm
      have he : F ∘ H.dualEdge = a := by funext e; simp [F]
      refine ⟨F, (H.flat_dual_iff F).mp (he.symm ▸ ha), fun u => ?_⟩
      rw [← he, H.cup_dual]
      rfl
    obtain ⟨F, hF, hf⟩ := cycle _ hp.flat₂
    obtain ⟨D, hD, hd⟩ := cycle _ hp.flat₁
    exact ⟨hp.flat₁, hp.flat₂, ⟨F, hF, (hf p).trans hp.yx, (hf q).trans hp.yy⟩,
      ⟨D, hD, (hd p).trans hp.xx, (hd q).trans hp.xy⟩⟩
  rintro ⟨hp, hq, ⟨F, hF, hfp, hfq⟩, ⟨D, hD, hdp, hdq⟩⟩
  let P := binaryBit ∘ p
  let Q := binaryBit ∘ q
  have fh := (H.flat_dual_iff F).mpr hF
  have dh := (H.flat_dual_iff D).mpr hD
  have fp : H.cup (F ∘ H.dualEdge) P = 1 := (H.cup_dual F P).trans hfp
  have fq : H.cup (F ∘ H.dualEdge) Q = 0 := (H.cup_dual F Q).trans hfq
  have dp : H.cup (D ∘ H.dualEdge) P = 0 := (H.cup_dual D P).trans hdp
  have dq : H.cup (D ∘ H.dualEdge) Q = 1 := (H.cup_dual D Q).trans hdq
  -- Pair with the two cycles to read off the coefficients of the flat labels.
  -- Record the potential at one vertex to fix its additive constant.
  let o := Classical.arbitrary R
  let code : ((R → ZMod 2) × ZMod 2 × ZMod 2) → {a // H.Flat a} × ZMod 2 :=
    fun ⟨f, x, y⟩ => (⟨H.gradient f + x • P + y • Q,
      ((H.flat_gradient f).add (hp.smul x)).add (hq.smul y)⟩, f o)
  have bij : Function.Bijective code := by
    refine (Fintype.bijective_iff_injective_and_card code).mpr ⟨?_, ?_⟩
    · rintro ⟨f, x, y⟩ ⟨k, r, s⟩ h
      have he : H.gradient f + x • P + y • Q = H.gradient k + r • P + s • Q :=
        congrArg (fun t => t.1.val) h
      have hx := congrArg (H.cup (F ∘ H.dualEdge)) he
      have hy := congrArg (H.cup (D ∘ H.dualEdge)) he
      simp only [cup_add_right, cup_smul_right, fh.cup_gradient_right, dh.cup_gradient_right,
        fp, fq, dp, dq, mul_zero, mul_one, add_zero, zero_add] at hx hy
      subst r s
      have hg : H.gradient f = H.gradient k := add_right_cancel (add_right_cancel he)
      have ho : f o = k o := congrArg Prod.snd h
      have same (e : R ⊕ R) : (f + k) (H.dst e) = (f + k) (src e) := by
        rw [← CharTwo.add_eq_zero, add_comm, Pi.add_apply, Pi.add_apply,
          add_add_add_comm, CharTwo.add_eq_zero]
        exact congrFun hg e
      have hfk : f = k := by
        funext u
        exact CharTwo.add_eq_zero.mp ((H.connected (f + k) (fun i => same (.inl i))
          (fun i => same (.inr i)) u o).trans (CharTwo.add_eq_zero.mpr ho))
      rw [hfk]
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, H.card_flat, pow_succ, mul_assoc]
  have xx : H.cup P P = 0 := hp.cup_self
  have yy : H.cup Q Q = 0 := hq.cup_self
  have decomp (a : R ⊕ R → ZMod 2) (ha : H.Flat a) :
      ∃ f, ∃ x y : ZMod 2, H.gradient f + x • P + y • Q = a := by
    obtain ⟨⟨f, x, y⟩, he⟩ := bij.surjective (⟨a, ha⟩, 0)
    exact ⟨f, x, y, congrArg (fun t => t.1.val) he⟩
  have unit_right : ∀ x y : ZMod 2, x * y = 1 → y = 1 := by decide
  refine ⟨hp, hq, xx, ?_, ?_, yy⟩
  · obtain ⟨f, x, y, h⟩ := decomp _ dh
    rw [← h, cup_add_left, cup_add_left, cup_smul_left, cup_smul_left,
      hq.cup_gradient_left, yy, mul_zero, add_zero, zero_add] at dq
    exact unit_right _ _ dq
  · obtain ⟨f, x, y, h⟩ := decomp _ fh
    rw [← h, cup_add_left, cup_add_left, cup_smul_left, cup_smul_left,
      hp.cup_gradient_left, xx, mul_zero, zero_add, zero_add] at fp
    exact unit_right _ _ fp

/-- Components of distinct nonzero charges in two even graphs share a rod.
The time coordinates may differ. Taking the graphs equal gives the contact
statement within one parity graph. -/
theorem Periods.pair_contact [DecidableEq R] [Nonempty R] {M : ℕ}
    {G : SpatialGrid R} {p q : R ⊕ R → Bool}
    (hp : G.Periods p q) (A B : GraphFKEdge R (R ⊕ R) M → Bool)
    (hA : binaryIncidence (graphFKSrc src) (graphFKDst G.dst) (binaryBit ∘ A) = 0)
    (hB : binaryIncidence (graphFKSrc src) (graphFKDst G.dst) (binaryBit ∘ B) = 0)
    (i : OddPart (graphFKSrc src) (graphFKDst G.dst) A)
    (j : OddPart (graphFKSrc src) (graphFKDst G.dst) B) :
    let u := fun r => partCharge (graphFKSrc src) (graphFKDst G.dst) A (spatialSeam r) i
    let v := fun r => partCharge (graphFKSrc src) (graphFKDst G.dst) B (spatialSeam r) j
    (u p, u q) ≠ (0, 0) → (v p, v q) ≠ (0, 0) → (u p, u q) ≠ (v p, v q) →
    ∃ r t t', oddPart (graphFKSrc src) (graphFKDst G.dst) A (r, t) = i ∧
      oddPart (graphFKSrc src) (graphFKDst G.dst) B (r, t') = j := by
  intro u v hu hv hne
  have det : ∀ a b c d : ZMod 2, (a, b) ≠ (0, 0) → (c, d) ≠ (0, 0) →
      (a, b) ≠ (c, d) → a * d + b * c ≠ 0 := by decide
  obtain ⟨e, f, he, hf, h⟩ := hp.contact (partEdges_cycle _ _ A hA i)
    (partEdges_cycle _ _ B hB j) (det _ _ _ _ hu hv hne)
  refine ⟨(graphFKDst G.dst e).1, (graphFKDst G.dst e).2, (graphFKSrc src f).2,
    (partEdges_eq_true _ _ _ he).2, ?_⟩
  rw [h]
  exact (partEdges_eq_true _ _ _ hf).1

/-- Equation (I.6) from flat labels and two unit cycles, uniformly over the
grid, the nonnegative spatial couplings, the field and the time mesh. -/
theorem exists_three_cover_of_unit_cycles {G : ℝ} (hG : 0 ≤ G) :
    ∃ a : ℝ, 0 < a ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (U : SpatialGrid V) (p q : V ⊕ V → Bool),
      U.Flat (binaryBit ∘ p) → U.Flat (binaryBit ∘ q) →
      (∃ F, binaryIncidence src U.dst F = 0 ∧ flux F p = 1 ∧ flux F q = 0) →
      (∃ D, binaryIncidence src U.dst D = 0 ∧ flux D p = 0 ∧ flux D q = 1) →
      ∀ K : V ⊕ V → ℝ, 0 ≤ K → ∀ g : ℝ, 0 < g → g ≤ G → ∀ M : ℕ,
        a ≤ U.coverRatio K g M p + U.coverRatio K g M q +
          U.coverRatio K g M (fun e => p e ^^ q e) := by
  obtain ⟨a, ha, h⟩ := exists_three_cover hG
  refine ⟨a, ha, ?_⟩
  intro V _ _ _ U p q hp hq hF hD
  exact h U p q ((periods_iff_unit_cycles p q).mpr ⟨hp, hq, hF, hD⟩)

end TFIMCKG.SpatialGrid
