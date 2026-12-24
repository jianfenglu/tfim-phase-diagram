module

public import TFIMCKG.NewResults.Reflection.Arithmetic
public import TFIMCKG.NewResults.Reflection.DoubleHit
public import TFIMCKG.NewResults.Reflection.Intervals

/-!
# A single remapping for every partner of an anchor

Appendix J.3.2, L4986–5008. With the anchor fixed, at most
4b + 4 shifts can miss and then fail to form a rank-two pair, where
b is the number of cuts missed by the anchor. No randomness of the
projections or independence of the exceptional sets is required.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {w h M : ℕ} [NeZero w] [NeZero h] {P Q : CylinderShape w h M}
    {x y : CylinderVertex w h}

theorem HorizontalChart.remap_sign (A : HorizontalChart P) (B : HorizontalChart Q)
    (hp : ChargedTrace P) (hq : ChargedTrace Q) (hz : ZeroHorizontalWinding P)
    (hx : visitsRod x P) (hy : visitsRod y P) (hxy : A.pos x ≤ A.pos y)
    (b : Bool) :
    ∃ E : Finset (Fin w), E.card ≤ 2*((w:ℤ) - A.pos y + A.pos x).toNat + 2 ∧
      ∀ t ∉ E, ¬ traceContact P (shiftShape (b,t) h M Q) →
        traceHub P (shiftShape (reflectAt (A.pos x) (b,t)) h M Q) := by
  let e := reflectionSign b
  obtain ⟨u,v,-,-,hd,hs⟩ := A.paired_intervals B hp hq hx hy e (reflectionSign_cases b)
  obtain ⟨E,hE,ht⟩ := reflection_two_residues (w := w) hxy (e * B.pos u) (e * B.pos v)
  refine ⟨E,hE,?_⟩
  intro t he hm
  obtain ⟨q,h₁,h₂,hr⟩ := ht t he (fun q hq' heq => by
    obtain ⟨z,r,hz',h⟩ := hd q hq'
    exact hm (hz'.contact A B (b,t) (h.symm ▸ heq)))
  obtain ⟨z,r,hzr,h₃⟩ := hs q h₁
  obtain ⟨z',r',hzr',h₄⟩ := hs (q+w) h₂
  refine A.hub_of_double B hp hq hz hzr hzr' _ ?_ ?_
  · simp only [reflectAt_apply,reflectionSign_not,neg_mul,sub_neg_eq_add]
    rw [show A.pos z + reflectionSign b * B.pos r = q from h₃,hr]
  · simp only [reflectAt_apply,reflectionSign_not,neg_mul,sub_neg_eq_add]
    exact h₄.trans (congrArg (· + (w:ℤ)) h₃.symm)

theorem HorizontalChart.remap (A : HorizontalChart P)
    (hp : ChargedTrace P) (hz : ZeroHorizontalWinding P)
    (hx : visitsRod x P) (hy : visitsRod y P) (hxy : A.pos x ≤ A.pos y)
    (hs : (w:ℤ) - missedCuts horizontalCut P ≤ A.pos y - A.pos x)
    (hq : ChargedTrace Q) :
    ∃ E : Finset (Bool × Fin w), E.card ≤ 4 * missedCuts horizontalCut P + 4 ∧
      ∀ z ∉ E, ¬ traceContact P (shiftShape z h M Q) →
        traceHub P (shiftShape (reflectAt (A.pos x) z) h M Q) := by
  by_cases hv : ZeroHorizontalWinding Q
  · obtain ⟨B⟩ := hq.chart hv
    choose E hc he using A.remap_sign B hp hq hz hx hy hxy
    let D := Finset.univ.biUnion (fun b => (E b).image (Prod.mk b))
    refine ⟨D,?_,?_⟩
    · have ht (b) (_ : b ∈ (Finset.univ : Finset Bool)) :
          ((E b).image (Prod.mk b)).card ≤ 2 * missedCuts horizontalCut P + 2 :=
        Finset.card_image_le.trans ((hc b).trans (by omega))
      refine (Finset.card_biUnion_le.trans (Finset.sum_le_sum ht)).trans ?_
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_bool,smul_eq_mul]
      omega
    · rintro ⟨b,t⟩ ht
      exact he b t fun hm => ht (Finset.mem_biUnion.mpr
        ⟨b,Finset.mem_univ _,Finset.mem_image.mpr ⟨t,hm,rfl⟩⟩)
  exact ⟨∅,by simp,fun z _ hm => (hv (vertical_partner_of_miss hp hz z hm)).elim⟩

theorem ChargedTrace.anchor_remap (hp : ChargedTrace P) :
    ∃ σ : Equiv.Perm (Bool × Fin w), ∀ Q : CylinderShape w h M, ChargedTrace Q →
      ∃ E : Finset (Bool × Fin w), E.card ≤ 4 * missedCuts horizontalCut P + 4 ∧
        ∀ z ∉ E, ¬ traceContact P (shiftShape z h M Q) →
          traceHub P (shiftShape (σ z) h M Q) := by
  by_cases hz : ZeroHorizontalWinding P
  · obtain ⟨A⟩ := hp.chart hz
    obtain ⟨x,y,hx,hy,he,hs⟩ := A.extrema hp
    exact ⟨reflectAt (A.pos x),fun _ hq => A.remap hp hz hx hy (he y hy).1 hs hq⟩
  exact ⟨flipOrientation,fun _ hq => ⟨∅,by simp,fun z _ => traceHub_flipOrientation hz hq z⟩⟩

/-- Undo the translation or reflection, use the fixed-anchor permutation,
then invert the new shift. -/
theorem ChargedTrace.moving_remap (hq : ChargedTrace Q) :
    ∃ σ : Equiv.Perm (Bool × Fin w), ∀ P : CylinderShape w h M, ChargedTrace P →
      ∃ E : Finset (Bool × Fin w), E.card ≤ 4 * missedCuts horizontalCut Q + 4 ∧
        ∀ z ∉ E, ¬ traceContact P (shiftShape z h M Q) →
          traceHub P (shiftShape (σ z) h M Q) := by
  obtain ⟨σ,hσ⟩ := hq.anchor_remap
  refine ⟨(inverseShift.trans σ).trans inverseShift,?_⟩
  intro P hp
  obtain ⟨E,he,hr⟩ := hσ P hp
  refine ⟨E.image inverseShift,Finset.card_image_le.trans he,?_⟩
  intro z hz hm
  have hh := hr (inverseShift z) (fun h => hz (Finset.mem_image.mpr
    ⟨_,h,inverseShift_inverseShift _⟩)) (mt (traceContact_shiftShape_right_iff z P Q).mpr hm)
  apply (traceHub_shiftShape_right_iff _ _ _).mpr
  simpa only [Equiv.trans_apply,inverseShift_inverseShift] using hh

omit [NeZero h] in
theorem inverse_reflectAt_apply (a : ℤ) (z : Bool × Fin w) :
    inverseShift (reflectAt a (inverseShift z)) =
      (!z.1, z.2 + (2 * reflectionSign z.1 * a) • (1:Fin w)) := by
  rcases z with ⟨b,t⟩
  cases b <;> simp [inverseShift_apply,reflectAt_apply,reflectionSign,sub_eq_add_neg]
  abel

end TFIMCKG
