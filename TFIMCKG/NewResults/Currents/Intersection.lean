module

public import TFIMCKG.NewResults.Currents.Grid

/-!
# Binary intersection on a spatial quotient torus

Appendix I.2.2, p. 108, L4556. Turning an edge and taking one step
identifies cycles with flat cochains. The count of binary cycles and the
two given periods then suffice to decompose any flat cochain.
-/

@[expose] public noncomputable section

namespace TFIMCKG.SpatialGrid

open scoped Classical

variable {R : Type} (G : SpatialGrid R)

/-- Edge across the corner at the head, used in the cup product. -/
def dualEdge : Equiv.Perm (R ⊕ R) :=
  (Equiv.sumCongr G.X G.Y).trans (Equiv.sumComm R R)

theorem dualEdge_inl (r : R) : G.dualEdge (.inl r) = .inr (G.X r) := rfl
theorem dualEdge_inr (r : R) : G.dualEdge (.inr r) = .inl (G.Y r) := rfl

section Dual

variable [Fintype R]

theorem cup_eq_sum (a b : R ⊕ R → ZMod 2) :
    G.cup a b = ∑ e, a e * b (G.dualEdge e) := by
  rw [cup, Finset.sum_add_distrib, Fintype.sum_sum_type]
  rfl

theorem cup_dual (D a : R ⊕ R → ZMod 2) :
    G.cup (D ∘ G.dualEdge) a = ∑ e, D e * a e := by
  rw [G.cup_eq_sum]
  exact Equiv.sum_comp G.dualEdge (fun e => D e * a e)

private theorem incidence_corner (D : R ⊕ R → ZMod 2) (r : R) :
    binaryIncidence src G.dst D (G.X (G.Y r)) =
      D (G.dualEdge (.inl r)) + D (G.dualEdge (.inr (G.X r))) +
      D (G.dualEdge (.inr r)) + D (G.dualEdge (.inl (G.Y r))) := by
  have hy : G.Y.symm (G.X (G.Y r)) = G.X r := by
    rw [G.commute, Equiv.symm_apply_apply]
  simp only [binaryIncidence_apply, Finset.sum_filter, Fintype.sum_sum_type,
    src, dst, Sum.elim_inl, Sum.elim_inr, id_eq, ← G.X.eq_symm_apply,
    ← G.Y.eq_symm_apply, Equiv.symm_apply_apply, hy,
    dualEdge_inl, dualEdge_inr]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, G.commute]
  ac_rfl

/-- The face equation for the dual labels is the incidence equation at the opposite corner. -/
theorem flat_dual_iff (D : R ⊕ R → ZMod 2) :
    G.Flat (D ∘ G.dualEdge) ↔ binaryIncidence src G.dst D = 0 := by
  simp only [Flat, Function.comp_apply, ← G.incidence_corner, funext_iff, Pi.zero_apply]
  symm
  rw [(G.Y.trans G.X).surjective.forall]
  rfl

variable [Nonempty R]

private theorem card_clusters :
    Fintype.card (Quotient (fkClusterSetoid src G.dst (fun _ => true))) = 1 := by
  let m := Quotient.mk (fkClusterSetoid src G.dst (fun _ => true))
  let o := Classical.arbitrary R
  let f : R → ZMod 2 := fun r => if m r = m o then 1 else 0
  have he (e : R ⊕ R) : f (G.dst e) = f (src e) := by
    have h : m (src e) = m (G.dst e) :=
      Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, rfl, rfl, rfl⟩)
    unfold f
    rw [h]
  refine Fintype.card_eq_one_iff.mpr ⟨m o, fun c => Quotient.inductionOn c ?_⟩
  intro r
  have h := G.connected f (fun i => he (.inl i)) (fun i => he (.inr i)) r o
  change m r = m o
  by_contra hne
  simp only [f, ite_eq_right hne, ite_true, zero_ne_one] at h

/-- There are two binary degrees of freedom beyond the gradients. -/
theorem card_flat :
    Fintype.card {a // G.Flat a} = 2 ^ (Fintype.card R + 1) := by
  let e : (binaryIncidence src G.dst).ker ≃ {a // G.Flat a} :=
    Equiv.subtypeEquiv (G.dualEdge.symm.arrowCongr (Equiv.refl _))
      (fun D => LinearMap.mem_ker.trans (G.flat_dual_iff D).symm)
  have h := card_ker_binaryIncidence src G.dst
  rw [G.card_clusters, Fintype.card_sum] at h
  rw [← Fintype.card_congr e]
  -- The generic count and the sum type use different decidable equality instances.
  convert! h using 1
  · congr 1
    exact Subsingleton.elim _ _
  · congr 1
    omega

end Dual

/-- Binary difference of a potential across each oriented edge. -/
def gradient (f : R → ZMod 2) (e : R ⊕ R) : ZMod 2 :=
  f (src e) + f (G.dst e)

theorem flat_gradient (f : R → ZMod 2) : G.Flat (G.gradient f) := by
  intro r
  simp only [gradient, src, dst, Sum.elim_inl, Sum.elim_inr, id_eq, G.commute]
  rw [ZModModule.add_add_add_cancel, add_assoc, ZModModule.add_add_add_cancel,
    ZModModule.add_self]

private theorem eq_of_gradient_eq {f g : R → ZMod 2} {o : R}
    (h : G.gradient f = G.gradient g) (ho : f o = g o) : f = g := by
  have he (e : R ⊕ R) : (f + g) (G.dst e) = (f + g) (src e) := by
    rw [← CharTwo.add_eq_zero, add_comm, Pi.add_apply, Pi.add_apply,
      add_add_add_comm, CharTwo.add_eq_zero]
    exact congrFun h e
  funext r
  apply CharTwo.add_eq_zero.mp
  exact (G.connected (f + g) (fun i => he (.inl i)) (fun i => he (.inr i)) r o).trans
    (CharTwo.add_eq_zero.mpr ho)

variable {G} {a b : R ⊕ R → ZMod 2}

theorem Flat.add (ha : G.Flat a) (hb : G.Flat b) : G.Flat (a + b) := by
  intro r
  simp only [Pi.add_apply]
  rw [add_add_add_comm _ _ (a (.inr (G.X r))), add_add_add_comm _ _ (a (.inr r)),
    add_add_add_comm, ha, hb, add_zero]

theorem Flat.smul (ha : G.Flat a) (x : ZMod 2) : G.Flat (x • a) := by
  intro r
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, ha r, mul_zero]

variable [Fintype R]

theorem Flat.cup_gradient_left (ha : G.Flat a) (f : R → ZMod 2) :
    G.cup (G.gradient f) a = 0 := by
  simp only [cup, gradient, src, dst, Sum.elim_inl, Sum.elim_inr, id_eq, add_mul,
    Finset.sum_add_distrib]
  -- Collect the four terms weighted by the potential at the initial corner.
  rw [Equiv.sum_comp G.X (fun r => f r * a (.inr r)),
    Equiv.sum_comp G.Y (fun r => f r * a (.inl r))]
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_eq_zero fun r _ => ?_
  calc
    _ = f r * (a (.inl r) + a (.inr (G.X r)) + a (.inr r) + a (.inl (G.Y r))) := by
      congr 1
      ac_rfl
    _ = 0 := by rw [ha, mul_zero]

theorem Flat.cup_gradient_right (ha : G.Flat a) (f : R → ZMod 2) :
    G.cup a (G.gradient f) = 0 := by
  simp only [cup, gradient, src, dst, Sum.elim_inl, Sum.elim_inr, id_eq, mul_add,
    Finset.sum_add_distrib]
  -- In the other order the common potential is at the opposite corner.
  rw [← Equiv.sum_comp G.Y (fun r => a (.inl r) * f (G.X r)),
    ← Equiv.sum_comp G.X (fun r => a (.inr r) * f (G.Y r))]
  simp only [G.commute, ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_eq_zero fun r _ => ?_
  calc
    _ = (a (.inl r) + a (.inr (G.X r)) + a (.inr r) + a (.inl (G.Y r))) *
        f (G.Y (G.X r)) := by
      congr 1
      ac_rfl
    _ = 0 := by rw [ha, zero_mul]

theorem cup_add_left (a b c : R ⊕ R → ZMod 2) :
    G.cup (a + b) c = G.cup a c + G.cup b c := by
  simp only [cup_eq_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem cup_add_right (a b c : R ⊕ R → ZMod 2) :
    G.cup a (b + c) = G.cup a b + G.cup a c := by
  simp only [cup_eq_sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem cup_smul_left (x : ZMod 2) (a b : R ⊕ R → ZMod 2) :
    G.cup (x • a) b = x * G.cup a b := by
  simp only [cup_eq_sum, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem cup_smul_right (x : ZMod 2) (a b : R ⊕ R → ZMod 2) :
    G.cup a (x • b) = x * G.cup a b := by
  simp only [cup_eq_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm _ x, Finset.mul_sum]

variable {p q : R ⊕ R → Bool}

private theorem Periods.cup_p (hp : G.Periods p q) (f : R → ZMod 2) (x y : ZMod 2) :
    G.cup (G.gradient f + x • (binaryBit ∘ p) + y • (binaryBit ∘ q)) (binaryBit ∘ p) = y := by
  rw [cup_add_left, cup_add_left, cup_smul_left, cup_smul_left,
    hp.flat₁.cup_gradient_left, hp.xx, hp.yx, mul_zero, mul_one, zero_add, zero_add]

private theorem Periods.cup_q (hp : G.Periods p q) (f : R → ZMod 2) (x y : ZMod 2) :
    G.cup (G.gradient f + x • (binaryBit ∘ p) + y • (binaryBit ∘ q)) (binaryBit ∘ q) = x := by
  rw [cup_add_left, cup_add_left, cup_smul_left, cup_smul_left,
    hp.flat₂.cup_gradient_left, hp.xy, hp.yy, mul_zero, mul_one, zero_add, add_zero]

/-- Exact decomposition into a gradient and two periods. Recording the value
of the potential at one vertex removes the additive constant in the count. -/
theorem Periods.exists_gradient [Nonempty R] (hp : G.Periods p q) (ha : G.Flat a) :
    ∃ f, a = G.gradient f + G.cup a (binaryBit ∘ q) • (binaryBit ∘ p) +
      G.cup a (binaryBit ∘ p) • (binaryBit ∘ q) := by
  let o := Classical.arbitrary R
  let L : ((R → ZMod 2) × ZMod 2 × ZMod 2) → {b // G.Flat b} × ZMod 2 :=
    fun ⟨f, x, y⟩ =>
      (⟨G.gradient f + x • (binaryBit ∘ p) + y • (binaryBit ∘ q),
        ((G.flat_gradient f).add (hp.flat₁.smul x)).add (hp.flat₂.smul y)⟩, f o)
  have hL : Function.Bijective L := by
    apply (Fintype.bijective_iff_injective_and_card L).mpr
    constructor
    · rintro ⟨f, x, y⟩ ⟨g, u, v⟩ h
      have ho : f o = g o := congrArg Prod.snd h
      have he : G.gradient f + x • (binaryBit ∘ p) + y • (binaryBit ∘ q) =
          G.gradient g + u • (binaryBit ∘ p) + v • (binaryBit ∘ q) :=
        congrArg (fun z => z.1.val) h
      have hx := congrArg (fun b => G.cup b (binaryBit ∘ q)) he
      have hy := congrArg (fun b => G.cup b (binaryBit ∘ p)) he
      simp only [hp.cup_q] at hx
      simp only [hp.cup_p] at hy
      subst u v
      have hf := G.eq_of_gradient_eq (add_right_cancel (add_right_cancel he)) ho
      rw [hf]
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, G.card_flat,
        pow_succ, mul_assoc]
  obtain ⟨⟨f, x, y⟩, h⟩ := hL.surjective (⟨a, ha⟩, 0)
  have he : G.gradient f + x • (binaryBit ∘ p) + y • (binaryBit ∘ q) = a :=
    congrArg (fun z => z.1.val) h
  refine ⟨f, ?_⟩
  rw [← he, hp.cup_p, hp.cup_q]

/-- The binary intersection number is the determinant of the two fluxes. -/
theorem Periods.intersection {R : Type} [Fintype R] [Nonempty R] {G : SpatialGrid R}
    {p q : R ⊕ R → Bool} (hp : G.Periods p q) {F D : R ⊕ R → ZMod 2}
    (hF : binaryIncidence src G.dst F = 0) (hD : binaryIncidence src G.dst D = 0) :
    (∑ r, (F (.inl r) * D (.inr (G.X r)) + F (.inr r) * D (.inl (G.Y r)))) =
      flux F p * flux D q + flux F q * flux D p := by
  have ha := (G.flat_dual_iff F).mpr hF
  obtain ⟨f, hf⟩ := hp.exists_gradient ((G.flat_dual_iff D).mpr hD)
  change G.cup F D = _
  refine (G.cup_eq_sum F D).trans ((G.cup_dual F (D ∘ G.dualEdge)).symm.trans ?_)
  rw [hf]
  simp only [cup_add_right, ha.cup_gradient_right, zero_add, cup_smul_right]
  simp only [G.cup_dual]
  exact congrArg₂ (· + ·) (mul_comm (flux D q) (flux F p)) (mul_comm (flux D p) (flux F q))

end TFIMCKG.SpatialGrid
