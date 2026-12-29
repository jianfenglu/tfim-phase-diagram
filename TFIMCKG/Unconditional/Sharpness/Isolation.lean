module

public import TFIMCKG.Unconditional.Sharpness.Cluster
public import TFIMCKG.Unconditional.Sharpness.Cost

/-!
Independence when all bonds across a cut are closed. The proof exchanges
the exterior bonds and spins of two replicas, keeping each interior fixed.
No graph simplicity or connectedness hypothesis is needed.
-/
@[expose] public noncomputable section

namespace TFIMCKG.Sharpness
open scoped Classical
open Finset
variable {V E A : Type}

theorem splice_twice (R : Set A) (a b : A → Bool) :
    R.piecewise (R.piecewise a b) (R.piecewise b a) = a := by
  funext i
  by_cases h : i ∈ R <;> simp [Set.piecewise,h]

theorem splice_sum [Fintype A] (R : Set A) (f : (A → Bool) → (A → Bool) → ℝ) :
    (∑ a, ∑ b, f (R.piecewise a b) (R.piecewise b a)) = ∑ a, ∑ b, f a b := by
  let F (p : (A → Bool) × (A → Bool)) :=
    (R.piecewise p.1 p.2, R.piecewise p.2 p.1)
  have h : Function.Involutive F := fun _ => Prod.ext (splice_twice ..) (splice_twice ..)
  have eq := Equiv.sum_comp (Function.Involutive.toPerm F h) (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  exact eq

theorem splice_closed (I : Set E) {H : Finset E} {a b : E → Bool}
    (ha : orderedFKAllValue H false a) (hb : orderedFKAllValue H false b) :
    orderedFKAllValue H false (I.piecewise a b) := by
  intro e he
  simp [Set.piecewise,ha _ he,hb _ he]

theorem splice_weight [Fintype E] (I : Set E) (J : E → ℝ) (a b : E → Bool) :
    fkBondWeight J (I.piecewise a b) * fkBondWeight J (I.piecewise b a) =
      fkBondWeight J a * fkBondWeight J b := by
  unfold fkBondWeight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases h : e ∈ I <;> simp [Set.piecewise,h,mul_comm]

variable {s d : E → V} {R : Set V} {H : Finset E}
variable (cut : ∀ e ∉ H, s e ∈ R ↔ d e ∈ R)
variable {a b : E → Bool} (ha : orderedFKAllValue H false a) (hb : orderedFKAllValue H false b)

include cut ha hb in
theorem splice_colors {x y : V → Bool} (hx : fkColorCompatible s d a x)
    (hy : fkColorCompatible s d b y) :
    fkColorCompatible s d ((s ⁻¹' R).piecewise a b) (R.piecewise x y) := by
  intro e he
  have h : e ∉ H := fun h => Bool.false_ne_true ((splice_closed _ ha hb e h).symm.trans he)
  by_cases hi : s e ∈ R
  · simpa only [Set.piecewise,hi,(cut _ h).mp hi,ite_true] using
      hx e (by simpa [Set.piecewise,hi] using he)
  · have ht := (cut _ h).not.mp hi
    simpa only [Set.piecewise,hi,ht,ite_false] using hy e (by simpa [Set.piecewise,hi] using he)

include cut ha hb in
theorem splice_compatible (x y : V → Bool) :
    (fkColorCompatible s d ((s ⁻¹' R).piecewise a b) (R.piecewise x y) ∧
      fkColorCompatible s d ((s ⁻¹' R).piecewise b a) (R.piecewise y x)) ↔
    (fkColorCompatible s d a x ∧ fkColorCompatible s d b y) := by
  constructor
  · rintro ⟨h,k⟩
    have hp := splice_colors cut (splice_closed _ ha hb) (splice_closed _ hb ha) h k
    have hq := splice_colors cut (splice_closed _ hb ha) (splice_closed _ ha hb) k h
    simpa only [splice_twice] using And.intro hp hq
  · exact fun h => ⟨splice_colors cut ha hb h.1 h.2, splice_colors cut hb ha h.2 h.1⟩

variable [Fintype V] [Fintype E] (J : E → ℝ)

private theorem combine {p q : Prop} [Decidable p] [Decidable q] (x y : ℝ) :
    (if p then x else 0) * (if q then y else 0) = if p ∧ q then x * y else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

include cut ha hb in
theorem splice_marginal :
    fkFreeBondMarginal s d J ((s ⁻¹' R).piecewise a b) *
      fkFreeBondMarginal s d J ((s ⁻¹' R).piecewise b a) =
    fkFreeBondMarginal s d J a * fkFreeBondMarginal s d J b := by
  unfold fkFreeBondMarginal
  rw [sum_mul_sum,sum_mul_sum,← splice_sum R]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hi := splice_compatible cut ha hb x y
  unfold fkJointWeight
  rw [combine,combine,splice_weight]
  exact if_congr hi rfl rfl

omit [Fintype V] [Fintype E] in
theorem closed_eqOn (S : Finset E) (a : E → Bool) :
    Set.EqOn (⊥ : E → Bool) a (↑S : Set E) ↔ orderedFKAllValue S false a :=
  ⟨fun h _ he => (h he).symm, fun h _ he => (h _ he).symm⟩

omit [Fintype V] [Fintype E] in
private theorem splice_insert (I : Set E) {i : E} (hi : i ∈ I)
    {a b : E → Bool} (hu : orderedFKAllValue (insert i H) false a)
    (hv : orderedFKAllValue H false b) :
    orderedFKAllValue (insert i H) false (I.piecewise a b) ∧
      orderedFKAllValue H false (I.piecewise b a) := by
  have hw : orderedFKAllValue H false a := fun e he => hu _ (mem_insert_of_mem he)
  refine ⟨fun e he => ?_,splice_closed _ hv hw⟩
  rcases mem_insert.mp he with rfl|he
  · exact (Set.piecewise_eq_of_mem _ _ _ hi).trans (hu _ (mem_insert_self ..))
  · exact splice_closed I hw hv _ he

include cut in
theorem isolate_cond (hJ : ∀ e, 0 < J e) {i : E} (hi : s i ∈ R)
    (f : (E → Bool) → ℝ)
    (hlocal : ∀ a b, orderedFKAllValue H false a → orderedFKAllValue H false b →
      f ((s ⁻¹' R).piecewise a b) = f b) :
    (bonds s d J hJ).cond (insert i H) f ⊥ = (bonds s d J hJ).cond H f ⊥ := by
  let μ := bonds s d J hJ
  let I := s ⁻¹' R
  change μ.cond (insert i H) f ⊥ = μ.cond H f ⊥
  rw [Law.cond,Law.cond,div_eq_div_iff (μ.mass_pos ..).ne' (μ.mass_pos ..).ne',
    mul_comm (∑ y, μ.restrict H ⊥ y * f y), Law.mass, Law.mass,
    sum_mul_sum, sum_mul_sum, ← splice_sum I]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_right_comm, ← mul_assoc]
  have ha : (orderedFKAllValue (insert i H) false (I.piecewise x y) ∧
      orderedFKAllValue H false (I.piecewise y x)) ↔
      (orderedFKAllValue (insert i H) false x ∧ orderedFKAllValue H false y) := by
    constructor
    · intro hp
      simpa only [splice_twice] using splice_insert I (show i ∈ I from hi) hp.1 hp.2
    · exact fun hp => splice_insert I hi hp.1 hp.2
  have hb := (and_congr (closed_eqOn (insert i H) (I.piecewise x y))
    (closed_eqOn H (I.piecewise y x))).trans ha
  rw [Law.restrict,Law.restrict,Law.restrict,Law.restrict,combine,combine]
  by_cases hc : orderedFKAllValue (insert i H) false x ∧ orderedFKAllValue H false y
  · rw [ite_eq_left (hb.mpr hc),ite_eq_left
      ⟨(closed_eqOn _ _).mpr hc.1,(closed_eqOn _ _).mpr hc.2⟩]
    have hd : orderedFKAllValue H false x := fun e he => hc.1 e (mem_insert_of_mem he)
    exact congrArg₂ (· * ·) (splice_marginal cut hd hc.2 J) (hlocal x y hd hc.2)
  · have hn := (and_congr (closed_eqOn (insert i H) x) (closed_eqOn H y)).not.mpr hc
    rw [ite_eq_right (hb.not.mpr hc),ite_eq_right hn,zero_mul,zero_mul]

end TFIMCKG.Sharpness
