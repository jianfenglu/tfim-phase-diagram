module

public import TFIMCKG.NewResults.Slab.Cut

/-!
# First contacts of a terminal with a prescribed set of rods

The set A is the exterior. An exterior terminal uses a crossing edge.
An interior terminal supplies its own address, at cost one. All contact
coefficients are determined by the exterior colors alone.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (s d : E → V) (A : Set V) {J : E → ℝ}

abbrev ReplicaPort := Option (SimonCrossingEdge s d A)

/-- The fallback x only occurs with zero coefficient. -/
def replicaPortVertex (x a : V) : ReplicaPort s d A → V
  | none => if a ∈ A then x else a
  | some e => simonOuter s d A e.val

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem replicaPortVertex_notMem {x : V} (hx : x ∉ A) (a : V) (i : ReplicaPort s d A) :
    replicaPortVertex s d A x a i ∉ A := by
  cases i with
  | none =>
    rw [replicaPortVertex]
    split
    · exact hx
    · assumption
  | some e => exact e.property.2

/-- Mass of a proposed contact, with the required color specified but
the interior colors yet undetermined. -/
def replicaPortMass (J : E → ℝ) (c : SpinConfig V) (h : Bool) (a : V) :
    ReplicaPort s d A → ℝ
  | none => if a ∈ A then 0 else 1
  | some e => if a ∈ A then replicaIncidence s d A J c h a e else 0

theorem replicaPortMass_nonneg (hJ : ∀ e, 0 ≤ J e) (c : SpinConfig V) (h : Bool)
    (a : V) (i : ReplicaPort s d A) : 0 ≤ replicaPortMass s d A J c h a i := by
  cases i with
  | none => rw [replicaPortMass]; split <;> norm_num
  | some e =>
    rw [replicaPortMass]
    split
    · exact replicaIncidence_nonneg s d A hJ c h a e
    · exact le_rfl

theorem replicaPortMass_congr (J : E → ℝ) {c c' : SpinConfig V} (hc : Set.EqOn c c' A)
    (h : Bool) (a : V) (i : ReplicaPort s d A) :
    replicaPortMass s d A J c h a i = replicaPortMass s d A J c' h a i := by
  cases i with
  | none => rfl
  | some e =>
    simp only [replicaPortMass]
    split
    next ha =>
      have he : replicaCoupling s d (simonInsideWeight s d A J) c =
          replicaCoupling s d (simonInsideWeight s d A J) c' := by
        funext j
        rw [replicaCoupling_inside, replicaCoupling_inside]
        simp only [simonInsideWeight,replicaCoupling]
        split
        next hj => rw [hc hj.1, hc hj.2]
        · exact rfl
      simp only [replicaIncidence, replicaPair, hc ha, hc e.property.1, he]
    · exact rfl

theorem replicaPair_le_ports (hJ : ∀ e, 0 ≤ J e) (c : SpinConfig V) (h : Bool)
    (x a : V) {b : V} (hb : b ∉ A) :
    replicaPair s d J c h a b ≤ 2 * ∑ i : ReplicaPort s d A,
      replicaPortMass s d A J c h a i *
        (if c (replicaPortVertex s d A x a i) = h then 1 else 0) := by
  rw [Fintype.sum_option]
  by_cases ha : a ∈ A
  · simp only [replicaPortMass,replicaPortVertex,ite_eq_left ha,zero_mul,zero_add]
    refine (replicaPair_le_incidences s d A hJ c h ha hb).trans_eq (congrArg (2 * ·) ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = replicaIncidence s d A J c h a i * (if c (simonOuter s d A i.val) = h then 1 else 0)
    split <;> simp
  · simp only [replicaPortMass,replicaPortVertex,ite_eq_right ha,zero_mul,
      Finset.sum_const_zero,add_zero,one_mul]
    by_cases he : c a = h
    · rw [ite_eq_left he,mul_one]
      exact (replicaPair_mem_unit s d hJ c h a b).2.trans (by norm_num)
    · rw [replicaPair_zero s d _ c h a b he, ite_eq_right he, mul_zero]

theorem replicaPorts_le_pair (hJ : ∀ e, 0 ≤ J e) (c : SpinConfig V) (h : Bool)
    (x a b : V) :
    ∑ i : ReplicaPort s d A, replicaPortMass s d A J c h a i *
      replicaPair s d (simonInsideWeight s d Aᶜ J) c h (replicaPortVertex s d A x a i) b ≤
      (1 + replicaCrossCost s d A J) * replicaPair s d J c h a b := by
  rw [Fintype.sum_option]
  by_cases ha : a ∈ A
  · simpa only [replicaPortMass,replicaPortVertex,ite_eq_left ha,zero_mul,zero_add] using
      replicaIncidences_le_pair s d A hJ c h a b
  · simp only [replicaPortMass,replicaPortVertex,ite_eq_right ha,zero_mul,
      Finset.sum_const_zero,add_zero,one_mul]
    exact (replicaPair_mono s d (simonInsideWeight_nonneg s d Aᶜ hJ)
      (simonInsideWeight_le s d Aᶜ hJ) c h a b).trans
      (le_mul_of_one_le_left (replicaPair_mem_unit s d hJ c h a b).1
        (le_add_of_nonneg_right (replicaCrossCost_nonneg s d A hJ)))

/-- Two possible orders of the matching cost at most a factor of two
on top of the two one-sided Simon–Lieb estimates. -/
theorem replicaMatch_le_ports (hJ : ∀ e, 0 ≤ J e) (c : SpinConfig V) (h : Bool)
    (z a b : V) {x y : V} (hx : x ∉ A) (hy : y ∉ A) :
    replicaMatch s d J c h a b x y ≤
      8 * ∑ i : ReplicaPort s d A, ∑ j : ReplicaPort s d A,
        (replicaPortMass s d A J c h a i * replicaPortMass s d A J c (!h) b j) *
        (if c (replicaPortVertex s d A z a i) = h ∧
            c (replicaPortVertex s d A z b j) = !h then 1 else 0) := by
  let F (g : Bool) (u : V) (i : ReplicaPort s d A) :=
    replicaPortMass s d A J c g u i * (if c (replicaPortVertex s d A z u i) = g then 1 else 0)
  have hF (g : Bool) (u : V) : 0 ≤ 2 * ∑ i, F g u i := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
    refine mul_nonneg (replicaPortMass_nonneg s d A hJ c g u i) ?_
    split <;> norm_num
  have hup (u v : V) (hu : u ∉ A) (hv : v ∉ A) :
      replicaPair s d J c h a u * replicaPair s d J c (!h) b v ≤
        (2 * ∑ i, F h a i) * (2 * ∑ j, F (!h) b j) :=
    mul_le_mul (replicaPair_le_ports s d A hJ c h z a hu)
      (replicaPair_le_ports s d A hJ c (!h) z b hv)
      (replicaPair_mem_unit s d hJ c (!h) b v).1 (hF h a)
  refine (add_le_add (hup x y hx hy) (hup y x hy hx)).trans_eq ?_
  rw [← two_mul, mul_mul_mul_comm (2:ℝ), Finset.sum_mul_sum, ← mul_assoc]
  rw [show (2:ℝ) * (2 * 2) = 8 by norm_num]
  refine congrArg (8 * ·) (Finset.sum_congr rfl fun i _ => ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold F
  by_cases ha : c (replicaPortVertex s d A z a i) = h <;>
    by_cases hb : c (replicaPortVertex s d A z b j) = !h <;> simp [ha,hb]

theorem replicaPorts_le_match (hJ : ∀ e, 0 ≤ J e) (c : SpinConfig V) (h : Bool)
    (z a b x y : V) :
    ∑ i : ReplicaPort s d A, ∑ j : ReplicaPort s d A,
      (replicaPortMass s d A J c h a i * replicaPortMass s d A J c (!h) b j) *
        replicaMatch s d (simonInsideWeight s d Aᶜ J) c h
          (replicaPortVertex s d A z a i) (replicaPortVertex s d A z b j) x y ≤
      (1 + replicaCrossCost s d A J)^2 * replicaMatch s d J c h a b x y := by
  let F (g : Bool) (u v : V) (i : ReplicaPort s d A) :=
    replicaPortMass s d A J c g u i * replicaPair s d (simonInsideWeight s d Aᶜ J)
      c g (replicaPortVertex s d A z u i) v
  let D := 1 + replicaCrossCost s d A J
  have hF (u v : V) : (∑ i, F h a u i) * (∑ j, F (!h) b v j) ≤
      D * replicaPair s d J c h a u * (D * replicaPair s d J c (!h) b v) :=
    mul_le_mul (replicaPorts_le_pair s d A hJ c h z a u)
      (replicaPorts_le_pair s d A hJ c (!h) z b v)
      (Finset.sum_nonneg fun j _ =>
        mul_nonneg (replicaPortMass_nonneg s d A hJ _ _ _ j)
          (replicaPair_mem_unit s d (simonInsideWeight_nonneg s d Aᶜ hJ) _ _ _ _).1)
      (mul_nonneg (add_nonneg zero_le_one (replicaCrossCost_nonneg s d A hJ))
        (replicaPair_mem_unit s d hJ c h a u).1)
  refine le_trans ?_ ((add_le_add (hF x y) (hF y x)).trans_eq ?_)
  · rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold F replicaMatch
    ring
  · unfold replicaMatch D
    ring

end TFIMCKG
