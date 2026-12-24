module

public import TFIMCKG.NewResults.Wire.Physical
public import TFIMCKG.NewResults.Wire.Translate
public import TFIMCKG.NewResults.Wire.Ports

/-!
# The probability of several escaping components

Appendix J.9.3, L5387–5396. Use the finite law at the actual aspect
and mesh. The origin can be changed freely before comparing tests.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Wire
open Glue
open scoped Classical

variable {w n M : ℕ} {K g : ℝ} {A B C : CylinderShape w n M → Prop}

theorem nonneg (hK : 0 < K) (hg : 0 < g) :
    0 ≤ graphFKCoupling (V := CylinderVertex w n) M (cylinderCoupling (w := w) (h := n) K K K) g :=
  graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK.le hK.le hK.le)

theorem law_mono (hK : 0 < K) (hg : 0 < g) (h : ∀ U, A U → B U) :
    law K g A ≤ law K g B := donorMass_mono _ _ (nonneg hK hg) h

theorem law_union (hK : 0 < K) (hg : 0 < g) (h : ∀ U, A U → B U ∨ C U) :
    law K g A ≤ law K g B + law K g C := donorMass_union _ _ (nonneg hK hg) h

theorem law_split (K g : ℝ) (A B : CylinderShape w n M → Prop) :
    law K g A = law K g (fun U => A U ∧ B U) + law K g (fun U => A U ∧ ¬ B U) := by
  simp only [law,donorMass_eq_joint,← add_div, orderedMeasuredEventMass,← Finset.sum_add_distrib]
  apply congrArg (· / _)
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : B (t.1 ⊔ t.2) <;> simp [h]

theorem law_diff (hK : 0 < K) (hg : 0 < g)
    (ha : ∀ U, C U → A U) (hb : ∀ U, C U → B U) :
    law K g (fun U => A U ∧ ¬ B U) ≤ law K g A - law K g C := by
  have h := law_mono hK hg (A := C) (B := fun U => A U ∧ B U)
    (fun U hc => ⟨ha U hc,hb U hc⟩)
  rw [law_split K g A B]
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl h).trans_eq (add_comm _ _))

theorem law_le_one (hK : 0 < K) (hg : 0 < g) (A : CylinderShape w n M → Prop) :
    law K g A ≤ 1 := by
  refine (law_mono hK hg (B := fun _ => True) (fun _ _ => trivial)).trans ?_
  simp only [law,donorMass_eq_joint,orderedMeasuredEventMass,↓reduceIte]
  exact div_self_le_one _

/-- k distinct components from the inner disk to outside the outer disk. -/
def event (z : CylinderVertex w n) (k r t : ℕ) (U : CylinderShape w n M) : Prop :=
  Several (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U (window M z r) (window M z t) k

variable [NeZero w] [NeZero n] {z : CylinderVertex w n} {k r t : ℕ}

theorem mem_window_add (b : CylinderVertex w n) (x : GraphFKVertex (CylinderVertex w n) M) :
    translateVertex b x ∈ window M (z+b) r ↔ x ∈ window M z r :=
  add_mem_centeredBox_add b x.1 z r

theorem escapes_add (b : CylinderVertex w n) (U : CylinderShape w n M)
    (x : GraphFKVertex (CylinderVertex w n) M) :
    Escapes (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (translate b U) (window M (z+b) r) (translateVertex b x) ↔
    Escapes (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U (window M z r) x := by
  unfold Escapes
  rw [← (translateVertex b).exists_congr_right]
  refine exists_congr fun y => and_congr (not_congr (mem_window_add b y)) ?_
  have h := via_translate_iff b U (D := Set.univ) (D' := Set.univ)
    (fun _ => Iff.rfl) x y
  simpa only [Set.preimage_univ, Via.univ_iff] using h

theorem event_add (b : CylinderVertex w n) (U : CylinderShape w n M) :
    event (z+b) k r t (translate b U) ↔ event z k r t U := by
  constructor
  · rintro ⟨a,ha,hp⟩
    let x (i) := (translateVertex b).symm (a i)
    have he (i) : translateVertex b (x i) = a i := Equiv.apply_symm_apply _ _
    refine ⟨x,fun i => ⟨(mem_window_add b _).mp ?_,(escapes_add b U _).mp ?_⟩,?_⟩
    · rw [he]; exact (ha i).1
    · rw [he]; exact (ha i).2
    intro i j hij hc
    have hh := (via_translate_centeredBox_iff b U z t (x i) (x j)).mpr hc
    rw [he,he] at hh
    exact hp hij hh
  rintro ⟨x,hx,hp⟩
  exact ⟨fun i => translateVertex b (x i),fun i =>
    ⟨(mem_window_add b _).mpr (hx i).1,(escapes_add b U _).mpr (hx i).2⟩,
    fun i j hij h => hp hij ((via_translate_centeredBox_iff b U z t _ _).mp h)⟩

theorem law_event_eq (K g : ℝ) (M : ℕ) (z c : CylinderVertex w n) (k r t : ℕ) :
    law K g (M := M) (event c k r t) = law K g (M := M) (event z k r t) := by
  unfold law
  rw [← donorMass_translate (c-z)]
  have he (U : CylinderShape w n M) : event c k r t (translate (c-z) U) ↔ event z k r t U := by
    simpa only [add_sub_cancel] using event_add (z := z) (k := k) (r := r) (t := t) (c-z) U
  simp_rw [he]

end TFIMCKG.Wire
