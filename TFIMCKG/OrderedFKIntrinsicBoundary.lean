module
public import TFIMCKG.OrderedBoundarySandwich

/-! Boundary comparison for arbitrary decreasing intrinsic events,
not just two-point connection. Conditioning freezes the actual
external bonds; the event continues to inspect only the interior
physical configuration, not contracted/external cluster paths. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E G : Type*} [Fintype V] [Fintype E] [Fintype G]

private theorem orderedFKBoundary_closed_weight (s d : E ⊕ G → V) (J : E ⊕ G → ℝ)
    (a : E → Bool) :
    fkBoundarySliceWeight s d J (a,fun _ => false) =
      fkBondWeight (J ∘ Sum.inr) (fun _ => false) *
        fkFreeBondMarginal (s ∘ Sum.inl) (d ∘ Sum.inl) (J ∘ Sum.inl) a := by
  have hW : fkBondWeight J (Sum.elim a (fun _ => false)) =
      fkBondWeight (J ∘ Sum.inr) (fun _ => false) * fkBondWeight (J ∘ Sum.inl) a := by
    unfold fkBondWeight
    rw [Fintype.prod_sum_type,mul_comm]
    rfl
  unfold fkBoundarySliceWeight fkFreeBondMarginal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hC : fkColorCompatible s d (Sum.elim a (fun _ => false)) z ↔
      fkColorCompatible (s ∘ Sum.inl) (d ∘ Sum.inl) a z := by
    constructor
    · intro h e he
      exact h (.inl e) he
    · intro h e he
      cases e with
      | inl e => exact h e he
      | inr e => simp at he
  unfold fkJointWeight
  rw [← hC,hW,mul_ite,mul_zero]

/-- Every positive-mass exterior slice pays no larger probability for
a decreasing interior-only event than the free interior law. This is
the finite comparison applicable to intrinsic path, sparse-contact,
and temporal-defect observables without replacing them by wired
connections. -/
theorem orderedFKIntrinsicSlice_decreasing_le_free
    (s d : E ⊕ G → V) (J : E ⊕ G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (b : G → Bool) (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight s d J) b)
    (A : (E → Bool) → ℝ) (hA : Antitone A) (hA₁ : ∀ a, A a ≤ 1) :
    finiteSliceMean (fkBoundarySliceWeight s d J) (fun w => A w.1) b ≤
      fkFreeAverage (s ∘ Sum.inl) (d ∘ Sum.inl) (J ∘ Sum.inl) A := by
  let w := fkBoundarySliceWeight s d J
  let F (z : (E → Bool) × (G → Bool)) := A z.1
  let Fc (z : (E → Bool) × (G → Bool)) := 1-F z
  let b₀ : G → Bool := fun _ => false
  let c := fkBondWeight (J ∘ Sum.inr) b₀
  have hc : 0 < c := by
    unfold c fkBondWeight b₀
    exact Finset.prod_pos fun j _ => by simpa using Real.exp_pos (-2*J (.inr j))
  have hw (a) : w (a,b₀) = c * fkFreeBondMarginal (s ∘ Sum.inl) (d ∘ Sum.inl) (J ∘ Sum.inl) a :=
    orderedFKBoundary_closed_weight s d J a
  have hZ : 0 < finiteSlicePartition w b₀ := by
    unfold finiteSlicePartition
    simp_rw [hw,← Finset.mul_sum]
    exact mul_pos hc (fkFreePartition_pos _ _ _ (fun e => hJ (.inl e)))
  have hComp (q : G → Bool) (hq : 0 < finiteSlicePartition w q) :
      finiteSliceMean w Fc q = 1-finiteSliceMean w F q := by
    unfold finiteSliceMean Fc
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,sub_div,show
      (∑ a : E → Bool,w (a,q)) / finiteSlicePartition w q = 1 from div_self hq.ne']
  have hFc : Monotone Fc := by
    intro z z' hz
    exact sub_le_sub_left (hA hz.1) _
  have hComp' := finiteSliceMean_mono_of_logSupermod w Fc
    (fun x => fkFreeBondMarginal_nonneg s d J hJ _) (fun x => sub_nonneg.mpr (hA₁ x.1))
    hFc (fkBoundarySliceWeight_logSupermodular s d J hJ)
    (show b₀ ≤ b from fun e => Bool.false_le _) hZ hb
  rw [hComp b₀ hZ,hComp b hb] at hComp'
  have hfree : finiteSliceMean w F b₀ =
      fkFreeAverage (s ∘ Sum.inl) (d ∘ Sum.inl) (J ∘ Sum.inl) A := by
    unfold finiteSliceMean finiteSlicePartition fkFreeAverage fkFreePartition
    simp_rw [hw,mul_assoc]
    rw [← Finset.mul_sum,← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc.ne'
  change finiteSliceMean w F b ≤ _
  rw [← hfree]
  linarith only [hComp']

end TFIMCKG
