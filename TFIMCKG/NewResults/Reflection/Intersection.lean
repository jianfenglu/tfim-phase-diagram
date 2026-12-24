module

public import TFIMCKG.NewResults.Lift.PeriodGrid

/-!
# Integer intersection of two flows on a rectangular torus

Appendix J.3.2, L4986–4990. Moving the second closed flow by one
step changes its dual cochain by a gradient. Summing the intersection
over all translations then yields the determinant of total signed
steps. Integer coefficients retain information lost modulo two.
-/

@[expose] public noncomputable section
namespace TFIMCKG.SpatialGrid
open scoped Classical

variable {R : Type} [Fintype R] (G : SpatialGrid R)

/-- Pair a signed edge flow with the gradient of an integer test function. -/
def flowTest (A B f : R → ℤ) : ℤ :=
  ∑ r, (A r * (f (G.X r) - f r) + B r * (f (G.Y r) - f r))

def ClosedFlow (A B : R → ℤ) : Prop := ∀ f, G.flowTest A B f = 0

def intersectionNumber (A B C D : R → ℤ) : ℤ :=
  ∑ r, (A r * D (G.X r) - B r * C (G.Y r))

variable {G} {A B C D : R → ℤ}

theorem ClosedFlow.corner (h : G.ClosedFlow C D) (r : R) :
    C (G.Y r) + D (G.X r) = C (G.X (G.Y r)) + D (G.X (G.Y r)) := by
  have ht := h (fun s => if s = G.X (G.Y r) then 1 else 0)
  have hy : G.Y.symm (G.X (G.Y r)) = G.X r := by rw [G.commute,Equiv.symm_apply_apply]
  simp only [flowTest,mul_sub,mul_ite,mul_one,mul_zero,← G.X.eq_symm_apply,
    ← G.Y.eq_symm_apply,Equiv.symm_apply_apply,hy,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at ht
  linarith only [ht]

theorem ClosedFlow.intersection_shift_x (h : G.ClosedFlow A B) (k : G.ClosedFlow C D) :
    G.intersectionNumber A B (C ∘ G.X) (D ∘ G.X) = G.intersectionNumber A B C D := by
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (h (fun r => D (G.X r)))
  rw [intersectionNumber,intersectionNumber,flowTest,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Function.comp_apply]
  linarith only [congrArg (fun t => B r * t) (k.corner r)]

theorem ClosedFlow.intersection_shift_y (h : G.ClosedFlow A B) (k : G.ClosedFlow C D) :
    G.intersectionNumber A B (C ∘ G.Y) (D ∘ G.Y) = G.intersectionNumber A B C D := by
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (h (fun r => - C (G.Y r)))
  rw [intersectionNumber,intersectionNumber,flowTest,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Function.comp_apply,← G.commute]
  linarith only [congrArg (fun t => A r * t) (k.corner r)]

theorem ClosedFlow.translate (h : G.ClosedFlow C D) (T : Equiv.Perm R)
    (hx : ∀ r, T (G.X r) = G.X (T r)) (hy : ∀ r, T (G.Y r) = G.Y (T r)) :
    G.ClosedFlow (C ∘ T) (D ∘ T) := by
  intro f
  refine Eq.trans ?_ (h (f ∘ T.symm))
  unfold flowTest
  exact Fintype.sum_equiv T _ _ fun r => by
    simp only [Function.comp_apply,← hx,← hy,Equiv.symm_apply_apply]

omit [Fintype R] in
theorem eq_of_steps {S : Type} (G : SpatialGrid R) (f : R → S)
    (hx : ∀ r, f (G.X r) = f r) (hy : ∀ r, f (G.Y r) = f r)
    (i j : R) : f i = f j := by
  have he := G.connected (fun r => if f i = f r then 1 else 0)
    (fun r => by rw [hx]) (fun r => by rw [hy]) i j
  by_contra hn
  simp [hn] at he

variable {w h : ℕ} [NeZero w] [NeZero h] {a b c d : CylinderVertex w h → ℤ}

omit [NeZero w] [NeZero h] in
private theorem rectangle_X_add (r t : CylinderVertex w h) :
    (rectangle w h).X (r+t) = (rectangle w h).X r + t := by
  ext <;> simp [rectangle,finRotate_apply,add_right_comm]

omit [NeZero w] [NeZero h] in
private theorem rectangle_Y_add (r t : CylinderVertex w h) :
    (rectangle w h).Y (r+t) = (rectangle w h).Y r + t := by
  ext <;> simp [rectangle,finRotate_apply,add_right_comm]

theorem ClosedFlow.intersection_add (ha : (rectangle w h).ClosedFlow a b)
    (hc : (rectangle w h).ClosedFlow c d) (t : CylinderVertex w h) :
    (rectangle w h).intersectionNumber a b (fun r => c (r+t)) (fun r => d (r+t)) =
      (rectangle w h).intersectionNumber a b c d := by
  let G := rectangle w h
  let f (s : CylinderVertex w h) := G.intersectionNumber a b (fun r => c (r+s)) (fun r => d (r+s))
  have htr (s) : G.ClosedFlow (fun r => c (r+s)) (fun r => d (r+s)) :=
    hc.translate (Equiv.addRight s) (fun r => (rectangle_X_add r s).symm)
      (fun r => (rectangle_Y_add r s).symm)
  have hx (s) : f (G.X s) = f s := by
    have he (r) : r + G.X s = G.X r + s := by
      rw [add_comm,← rectangle_X_add,add_comm,rectangle_X_add]
    simp only [f,he]
    exact ha.intersection_shift_x (htr s)
  have hy (s) : f (G.Y s) = f s := by
    have he (r) : r + G.Y s = G.Y r + s := by
      rw [add_comm,← rectangle_Y_add,add_comm,rectangle_Y_add]
    simp only [f,he]
    exact ha.intersection_shift_y (htr s)
  simpa only [f,add_zero] using eq_of_steps G f hx hy t 0

theorem ClosedFlow.intersection_det (ha : (rectangle w h).ClosedFlow a b)
    (hc : (rectangle w h).ClosedFlow c d) :
    (Fintype.card (CylinderVertex w h) : ℤ) * (rectangle w h).intersectionNumber a b c d =
      (∑ r, a r) * (∑ r, d r) - (∑ r, b r) * (∑ r, c r) := by
  let G := rectangle w h
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => ha.intersection_add hc t)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at he
  rw [← he]
  unfold intersectionNumber
  rw [Finset.sum_comm, Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact congrArg₂ (· - ·) (congrArg (a r * ·) (Equiv.sum_comp (Equiv.addLeft (G.X r)) d))
    (congrArg (b r * ·) (Equiv.sum_comp (Equiv.addLeft (G.Y r)) c))

theorem ClosedFlow.parallel (ha : (rectangle w h).ClosedFlow a b)
    (hc : (rectangle w h).ClosedFlow c d)
    (hX : ∀ r, a r = 0 ∨ d ((rectangle w h).X r) = 0)
    (hY : ∀ r, b r = 0 ∨ c ((rectangle w h).Y r) = 0) :
    (∑ r, a r) * (∑ r, d r) = (∑ r, b r) * (∑ r, c r) := by
  apply sub_eq_zero.mp
  rw [← ha.intersection_det hc]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ =>
    sub_eq_zero.mpr ((mul_eq_zero.mpr (hX r)).trans (mul_eq_zero.mpr (hY r)).symm))

end TFIMCKG.SpatialGrid
