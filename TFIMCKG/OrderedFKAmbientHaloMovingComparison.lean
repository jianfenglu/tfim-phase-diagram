module
public import TFIMCKG.OrderedFKAmbientHaloFirstExit
public import TFIMCKG.OrderedFKWindowPointColumnStable

/-! Finite-to-finite and eventual-code comparisons on the actual
nested centered halo. No probabilistic monotone volume coupling is
assumed for these pointwise path comparisons. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set
open scoped Classical

theorem orderedCenteredHaloPinned_antitone {r m R : ℕ} (hrm : r≤m) (hmR : m<R) :
    orderedCenteredHaloPinned m R⊆orderedCenteredHaloPinned r R := by
  intro x hx hy
  change ¬orderedCenteredDLRCore m R x at hx
  change orderedCenteredDLRCore r R x at hy
  apply hx
  unfold orderedCenteredDLRCore orderedRectInside at hy ⊢
  omega

/-- A moving outer-wall hit implies a hit of each smaller fixed
centered boundary. This direction is independent of stochastic order. -/
theorem orderedFKAmbientHaloMovingHit_subset_fixed {r m : ℕ} (hrm : r<m)
    (x : Site (2*r+1)) (t : ℝ) :
    orderedFKWindowPointColumnEvent orderedRectBondSrc orderedRectBondDst
      {v | criticalBoxBoundary (m+1) v}
      (orderedCenteredDLRVertexEquiv (hrm.trans (Nat.lt_succ_self m)) (.inl x)) t
      (orderedFKCenteredTag (m+1)) ⊆
    orderedFKWindowPointColumnEvent orderedRectBondSrc orderedRectBondDst
      {v | criticalBoxBoundary (r+1) v}
      (orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl x)) t
      (orderedFKCenteredTag (r+1)) := by
  rw [←orderedFKAmbientWiredShell_pins m,
    ←orderedFKAmbientHaloPointColumn_event_eq (hrm.trans (Nat.lt_succ_self m)) x t]
  intro C hC
  change (∀ᶠ n : ℕ in atTop,_) at hC ⊢
  filter_upwards [hC] with n hn
  obtain ⟨y,hy,hxy⟩ := hn
  exact ⟨y,orderedCenteredHaloPinned_antitone hrm.le (Nat.lt_succ_self m) hy,hxy⟩

variable {V E : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)]

/-- On a simple decoded local sample, the mesh source-to-wall query
eventually has its exact code-event value, including when false. -/
theorem orderedFKWindowPointColumn_dyadic_eventually_faithful
    (s d : E→V) (P : Set V) (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (x : CircleGraphQuery V Q) (f : E⊕V→OrderedFKAmbientTag)
    (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (C : OrderedFKAmbientDyadicCode) (hC : OrderedFKAmbientSimpleDecoded C) :
    ∀ᶠ n : ℕ in atTop,
      orderedFKWindowPointColumnDyadic s d P x.1 x.2.val (orderedFKDyadicRestrict f C) n ↔
      C∈orderedFKWindowPointColumnEvent s d P x.1 x.2.val f := by
  obtain ⟨w,hw⟩ := orderedFKWindowDecodedSample_exists C hC f
  have hW (j : Fin w.1) : (w.2 j).2∈Set.Ico (0:ℝ) 1 :=
    orderedFKDecodedTime_mem_unit ((hw (w.2 j)).1 ⟨j,rfl⟩)
  have hmesh : Tendsto orderedFKDyadicMeshSize atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    have h : n<2^n := n.lt_two_pow_self
    unfold orderedFKDyadicMeshSize
    omega
  have h1 := hmesh.eventually
    (orderedFKWindowPointColumn_stable_under_supported_marks s d P w Q hW hQ x)
  have h2 := orderedFKWindowPointColumn_eventual_supported_sample s d P w Q hW hQ x
  have hCw := orderedFKWindowDecodedSample_code_eq C hC f hf w hw
  filter_upwards [h1] with n hn
  have hp : C∈orderedFKWindowPointColumnEvent s d P x.1 x.2.val f ↔
      orderedFKWindowPointColumnCircle s d P Q x w := by
    unfold orderedFKWindowPointColumnEvent
    simp only [Set.mem_ofPred_eq,hCw]
    exact h2
  unfold orderedFKWindowPointColumnDyadic
  rw [hCw,orderedFKDyadicCodeMeshOpen_physical w hW]
  exact hn.trans hp.symm

/-- If local mesh two-point and two one-point wall tests have stabilized,
the finite wired upper event is exactly the intrinsic local pair OR
the simultaneous true hits of the two entire target sets. -/
theorem orderedFKWindowPointColumn_wiredUpper_of_stable
    {P Q R : ℕ→Prop} {p q r : Prop}
    (hP : ∀ᶠ n in atTop,P n↔p) (hQ : ∀ᶠ n in atTop,Q n↔q)
    (hR : ∀ᶠ n in atTop,R n↔r) :
    (∀ᶠ n : ℕ in atTop,P n∨(Q n∧R n)) ↔ p∨(q∧r) := by
  have h : ∀ᶠ n : ℕ in atTop,(P n∨(Q n∧R n))↔p∨(q∧r) := by
    filter_upwards [hP,hQ,hR] with n hn hm hk
    rw [hn,hm,hk]
  constructor
  · intro H
    obtain ⟨n,hn,hH⟩ := (h.and H).exists
    exact hn.mp hH
  · intro H
    exact h.mono fun _ hn=>hn.mpr H

end TFIMCKG
