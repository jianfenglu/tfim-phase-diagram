module

public import TFIMCKG.OrderedEdwardsSokal
public import Mathlib.Algebra.Order.Floor.Ring

/-! Intrinsic FK connectivity and cluster counts are unchanged by
contracting connected fibers, e.g. event-free vertical intervals.
This is a deterministic step towards a continuum time-circle coupling. -/
@[expose] public noncomputable section
namespace TFIMCKG

/-- If every collapsed fiber is connected, all physical edges project to
connected pairs, and each target edge lifts to an actual open edge, then
the contraction preserves intrinsic connectivity in both directions.
No boundary wiring is inserted. -/
theorem fkIntrinsicConnected_contract_iff {V W E F : Type*}
    (s d : E → V) (u v : F → W) (a : E → Bool) (b : F → Bool) (p : V → W)
    (hp : Function.Surjective p)
    (hfib : ∀ x y, p x = p y → fkIntrinsicConnected s d a x y)
    (hout : ∀ e, a e = true → fkIntrinsicConnected u v b (p (s e)) (p (d e)))
    (hin : ∀ e, b e = true → ∃ e', a e' = true ∧ p (s e') = u e ∧ p (d e') = v e)
    {x y : V} :
    fkIntrinsicConnected s d a x y ↔ fkIntrinsicConnected u v b (p x) (p y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    | rel x y he =>
      obtain ⟨e,he,rfl,rfl⟩ := he
      exact hout e he
  · intro h
    have aux : ∀ w z, fkIntrinsicConnected u v b w z →
        ∀ i j, p i = w → p j = z → fkIntrinsicConnected s d a i j := by
      intro w z hw
      induction hw with
      | refl w => exact fun i j hi hj => hfib i j (hi.trans hj.symm)
      | symm _ _ _ ih =>
        exact fun i j hi hj => Relation.EqvGen.symm _ _ (ih j i hj hi)
      | rel w z hz =>
        obtain ⟨e, he, rfl, rfl⟩ := hz
        obtain ⟨e', he', hs', hd'⟩ := hin e he
        intro i j hi hj
        exact Relation.EqvGen.trans _ _ _ (hfib i _ (hi.trans hs'.symm))
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨e',he',rfl,rfl⟩)
            (hfib _ j (hd'.trans hj.symm)))
      | trans w z t hw hz ih₁ ih₂ =>
        intro i j hi hj
        obtain ⟨k,hk⟩ := hp z
        exact Relation.EqvGen.trans _ _ _ (ih₁ i k hi hk) (ih₂ k j hk hj)
    exact aux (p x) (p y) h x y rfl rfl

/-- The induced equivalence of FK clusters after contraction. Thus the
true random-cluster factor (not merely pair connectivity) is invariant. -/
def fkClusters_contractEquiv {V W E F : Type*}
    (s d : E → V) (u v : F → W) (a : E → Bool) (b : F → Bool) (p : V → W)
    (hp : Function.Surjective p)
    (hfib : ∀ x y, p x = p y → fkIntrinsicConnected s d a x y)
    (hout : ∀ e, a e = true → fkIntrinsicConnected u v b (p (s e)) (p (d e)))
    (hin : ∀ e, b e = true → ∃ e', a e' = true ∧ p (s e') = u e ∧ p (d e') = v e) :
    Quotient (fkClusterSetoid s d a) ≃ Quotient (fkClusterSetoid u v b) := by
  let f : Quotient (fkClusterSetoid s d a) → Quotient (fkClusterSetoid u v b) :=
    Quotient.map p (fun _ _ h => (fkIntrinsicConnected_contract_iff s d u v a b p hp hfib hout hin).mp h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro he
        apply Quotient.sound
        apply (fkIntrinsicConnected_contract_iff s d u v a b p hp hfib hout hin).mpr
        exact Quotient.exact he
  · intro y
    induction y using Quotient.inductionOn with
    | _ y =>
      obtain ⟨x,rfl⟩ := hp y
      exact ⟨Quotient.mk _ x,rfl⟩

/-- Component-count preservation is exactly what is needed for the
cluster fugacity to survive time subdivision/contraction. -/
theorem fkClusterCount_contract {V W E F : Type*}
    (s d : E → V) (u v : F → W) (a : E → Bool) (b : F → Bool) (p : V → W)
    (hp : Function.Surjective p)
    (hfib : ∀ x y, p x = p y → fkIntrinsicConnected s d a x y)
    (hout : ∀ e, a e = true → fkIntrinsicConnected u v b (p (s e)) (p (d e)))
    (hin : ∀ e, b e = true → ∃ e', a e' = true ∧ p (s e') = u e ∧ p (d e') = v e) :
    Nat.card (Quotient (fkClusterSetoid s d a)) = Nat.card (Quotient (fkClusterSetoid u v b)) :=
  Nat.card_congr (fkClusters_contractEquiv s d u v a b p hp hfib hout hin)

/-- Discretize a point of the half-open unit time circle, without a
convention-dependent endpoint collapse. -/
def fkTimeBin (N : ℕ) (t : ℝ) : ℤ := ⌊(N : ℝ) * t⌋

theorem fkTimeBin_bounds {N : ℕ} (hN : 0 < N) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < 1) :
    0 ≤ fkTimeBin N t ∧ fkTimeBin N t < N := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold fkTimeBin
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg hN'.le h₀), Int.floor_lt.mpr ?_⟩
  push_cast
  simpa only [mul_one] using mul_lt_mul_of_pos_left h₁ hN'


/-- Distinct times in any finite mark list have strictly ordered mesh
bins on every sufficiently fine mesh. Thus order-dependent crossing
decisions do not have to choose a tie-break rule in the limit. -/
theorem eventually_fkTimeBin_preserves_order {I : Type*} [Finite I] (t : I → ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ i j, t i < t j → fkTimeBin N (t i) < fkTimeBin N (t j) := by
  refine Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => ?_))
  by_cases h : t i < t j
  · let δ := t j - t i
    have hp : 0 < δ := sub_pos.mpr h
    obtain ⟨M, hM⟩ := exists_nat_ge δ⁻¹
    apply Filter.eventually_atTop.mpr
    refine ⟨M, fun N hN _ => ?_⟩
    have hNd : 1 ≤ (N:ℝ)*δ := by
      have hN' : (M:ℝ) ≤ N := by exact_mod_cast hN
      simpa only [inv_mul_cancel₀ hp.ne'] using mul_le_mul_of_nonneg_right (hM.trans hN') hp.le
    change ⌊(N:ℝ)*t i⌋ < ⌊(N:ℝ)*t j⌋
    by_contra hf
    have hcast : (⌊(N:ℝ)*t j⌋ : ℝ) ≤ (⌊(N:ℝ)*t i⌋ : ℝ) := by
      exact_mod_cast le_of_not_gt hf
    have lo := Int.floor_le ((N:ℝ)*t i)
    have hi := Int.lt_floor_add_one ((N:ℝ)*t j)
    dsimp [δ] at hNd
    rw [mul_sub] at hNd
    linarith
  · exact Filter.Eventually.of_forall (fun _ ht => False.elim (h ht))

end TFIMCKG
