module

public import TFIMCKG.OrderedRectangleCrossing
public import TFIMCKG.FiniteFKCorrelation

/-! Finite field variation for an FK event which does not inspect the
ghost edges. Its normalized event numerator is an exponential spin tilt
with the same fixed nonnegative event weights. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical Topology

section SumGraph
variable {V E G : Type*} [Fintype V] [Fintype E] [Fintype G]

def fkAddGhostCoupling (J : E → ℝ) (D : G → ℝ) (s : ℝ) : E ⊕ G → ℝ :=
  Sum.elim J (fun e => s * D e)

private def fkSplitBonds (E G : Type*) : (E ⊕ G → Bool) ≃ (E → Bool) × (G → Bool) where
  toFun w := (w ∘ Sum.inl,w ∘ Sum.inr)
  invFun p := Sum.elim p.1 p.2
  left_inv w := by funext e; cases e <;> rfl
  right_inv _ := rfl

omit [Fintype V] in
private theorem fkJoint_sum_elim (src dst : E → V) (srcG dstG : G → V)
    (J : E → ℝ) (JG : G → ℝ) (a : E → Bool) (b : G → Bool) (z : V → Bool) :
    fkJointWeight (Sum.elim src srcG) (Sum.elim dst dstG) (Sum.elim J JG) (Sum.elim a b) z =
      fkJointWeight src dst J a z * fkJointWeight srcG dstG JG b z := by
  have h : fkColorCompatible (Sum.elim src srcG) (Sum.elim dst dstG) (Sum.elim a b) z ↔
      fkColorCompatible src dst a z ∧ fkColorCompatible srcG dstG b z := by
    constructor
    · intro h
      exact ⟨fun e => h (.inl e), fun e => h (.inr e)⟩
    · rintro ⟨h₁,h₂⟩ (e|e)
      · exact h₁ e
      · exact h₂ e
  unfold fkJointWeight
  rw [h]
  by_cases ha : fkColorCompatible src dst a z <;> by_cases hb : fkColorCompatible srcG dstG b z <;>
    simp [ha,hb,fkBondWeight,Fintype.prod_sum_type]
  congr 1

/-- Pre-summing the chosen variable ghost bonds leaves a fixed Edwards–Sokal
weight for the physical event, indexed only by the spin configuration. -/
def fkGhostEventSpinWeight (src dst : E → V) (J : E → ℝ) (P : (E → Bool) → Prop) (z : V → Bool) : ℝ :=
  ∑ a : E → Bool, if P a then fkJointWeight src dst J a z else 0

/-- Exact exponential tilt for any event not inspecting the ghost bonds.
The exponential normalizer below is explicit and common to all events. -/
theorem fkGhostEventWeightedMass_eq_tilt (src dst : E → V) (srcG dstG : G → V)
    (J : E → ℝ) (D : G → ℝ) (P : (E → Bool) → Prop) (F : (V → Bool) → ℝ) (t : ℝ) :
    (∏ e : G, Real.exp (t*D e)) *
      (∑ a : E ⊕ G → Bool, if P (a ∘ Sum.inl) then
        (∑ z : V → Bool, F z *
          fkJointWeight (Sum.elim src srcG) (Sum.elim dst dstG) (fkAddGhostCoupling J D t) a z) else 0) =
      ∑ z : V → Bool, (F z * fkGhostEventSpinWeight src dst J P z) *
        Real.exp (t * fkDirectionalEnergy srcG dstG D z) := by
  let Q := ∏ e : G, Real.exp (t*D e)
  let A := fun a => ∑ z : V → Bool, F z *
    fkJointWeight (Sum.elim src srcG) (Sum.elim dst dstG) (fkAddGhostCoupling J D t) a z
  have hsplit : (∑ a : E ⊕ G → Bool, if P (a ∘ Sum.inl) then A a else 0) =
      ∑ p : (E → Bool) × (G → Bool), if P p.1 then A (Sum.elim p.1 p.2) else 0 := by
    apply Fintype.sum_equiv (fkSplitBonds E G)
    intro a
    have h : Sum.elim (a ∘ Sum.inl) (a ∘ Sum.inr) = a := by
      funext e; cases e <;> rfl
    change (if P (a ∘ Sum.inl) then A a else 0) =
      (if P (a ∘ Sum.inl) then A (Sum.elim (a ∘ Sum.inl) (a ∘ Sum.inr)) else 0)
    rw [h]
  change Q * (∑ a : E ⊕ G → Bool, if P (a ∘ Sum.inl) then A a else 0) = _
  rw [hsplit,Fintype.sum_prod_type]
  let W (z : V → Bool) (a : E → Bool) := F z * (if P a then fkJointWeight src dst J a z else 0)
  let B (z : V → Bool) (b : G → Bool) :=
    fkJointWeight srcG dstG (fun e => t*D e) b z
  have hfactor (a : E → Bool) (b : G → Bool) :
      (if P a then A (Sum.elim a b) else 0) = ∑ z : V → Bool, W z a * B z b := by
    by_cases h : P a
    · simp only [h, ite_true, A, W, B, fkAddGhostCoupling, fkJoint_sum_elim, mul_assoc]
    · simp [h,W]
  simp_rw [hfactor]
  have hshuffle :
      (∑ a : E → Bool, ∑ b : G → Bool, ∑ z : V → Bool, W z a * B z b) =
      ∑ z : V → Bool, (∑ a : E → Bool, W z a) * ∑ b : G → Bool, B z b := by
    calc
      _ = ∑ a : E → Bool, ∑ z : V → Bool, ∑ b : G → Bool, W z a * B z b := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
  rw [hshuffle,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hW : (∑ a : E → Bool, W z a) = F z * fkGhostEventSpinWeight src dst J P z := by
    unfold W fkGhostEventSpinWeight
    rw [Finset.mul_sum]
  rw [hW,mul_left_comm Q]
  change _ * (Q * ∑ b, fkJointWeight srcG dstG (fun e => t*D e) b z) = _
  rw [← fkSpinWeight_eq_sum_fkJointWeight srcG dstG (fun e => t*D e)]
  congr 1
  simp only [fkSpinWeight,fkDirectionalEnergy,Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro e _
  congr 1
  ring

theorem fkGhostEventMass_eq_tilt (src dst : E → V) (srcG dstG : G → V)
    (J : E → ℝ) (D : G → ℝ) (P : (E → Bool) → Prop) (t : ℝ) :
    (∏ e : G, Real.exp (t*D e)) *
      (∑ a : E ⊕ G → Bool, if P (a ∘ Sum.inl) then
        fkFreeBondMarginal (Sum.elim src srcG) (Sum.elim dst dstG) (fkAddGhostCoupling J D t) a else 0) =
      ∑ z : V → Bool, fkGhostEventSpinWeight src dst J P z *
        Real.exp (t * fkDirectionalEnergy srcG dstG D z) := by
  simpa only [one_mul, fkFreeBondMarginal] using
    fkGhostEventWeightedMass_eq_tilt src dst srcG dstG J D P (fun _ => 1) t

end SumGraph

section Tilt
variable {I : Type*} [Fintype I]

/-- A finite exponential tilt: the derivative of its log is the mean of
the inserted observable with the true tilted normalizer. -/
theorem hasDerivAt_log_finiteExpTilt (a f : I → ℝ) (t : ℝ)
    (h : (∑ i, a i * Real.exp (t * f i)) ≠ 0) :
    HasDerivAt (fun s => Real.log (∑ i, a i * Real.exp (s * f i)))
      ((∑ i, f i * (a i * Real.exp (t * f i))) / (∑ i, a i * Real.exp (t * f i))) t := by
  have hx (i : I) : HasDerivAt (fun s => a i * Real.exp (s * f i))
      (f i * (a i * Real.exp (t * f i))) t := by
    have he := (((hasDerivAt_id t).mul_const (f i)).exp.const_mul (a i))
    change HasDerivAt (fun y => a i * Real.exp (y * f i))
      (a i * (Real.exp (t * f i) * (1 * f i))) t at he
    convert he using 1
    ring
  exact (HasDerivAt.fun_sum (fun i _ => hx i)).log h

end Tilt

section GhostDerivative
variable {V E G : Type*} [Fintype V] [Fintype E]

private def ghostFlipCluster (src dst : E → V) (a : E → Bool) (u : V) (s : V → Bool) : V → Bool :=
  fun x => if fkIntrinsicConnected src dst a u x then !s x else s x

omit [Fintype V] [Fintype E] in
private theorem ghostFlipCluster_involutive (src dst : E → V) (a : E → Bool) (u : V) :
    Function.Involutive (ghostFlipCluster src dst a u) := by
  intro s
  funext x
  by_cases h : fkIntrinsicConnected src dst a u x <;> simp [ghostFlipCluster, h]

omit [Fintype V] [Fintype E] in
private theorem ghostFlipCluster_compatible {src dst : E → V} {a : E → Bool} (u : V)
    {s : V → Bool} (hs : fkColorCompatible src dst a s) :
    fkColorCompatible src dst a (ghostFlipCluster src dst a u s) := by
  intro e he
  have h : fkIntrinsicConnected src dst a (src e) (dst e) :=
    Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩
  have hh : fkIntrinsicConnected src dst a u (src e) ↔ fkIntrinsicConnected src dst a u (dst e) :=
    ⟨fun p => Relation.EqvGen.trans _ _ _ p h,
      fun p => Relation.EqvGen.trans _ _ _ p (Relation.EqvGen.symm _ _ h)⟩
  by_cases hx : fkIntrinsicConnected src dst a u (src e)
  · simp [ghostFlipCluster, hx, hh.mp hx, hs e he]
  · have hx' : ¬ fkIntrinsicConnected src dst a u (dst e) := fun h' => hx (hh.mpr h')
    simp [ghostFlipCluster, hx, hx', hs e he]

omit [Fintype V] in
private theorem ghostFlipCluster_bond (src dst : E → V) (J : E → ℝ)
    (a : E → Bool) (u : V) (s : V → Bool) :
    fkJointWeight src dst J a (ghostFlipCluster src dst a u s) = fkJointWeight src dst J a s := by
  unfold fkJointWeight
  have h : fkColorCompatible src dst a (ghostFlipCluster src dst a u s) ↔
      fkColorCompatible src dst a s := by
    constructor
    · intro h
      have hh := ghostFlipCluster_compatible u h
      rw [ghostFlipCluster_involutive src dst a u s] at hh
      exact hh
    · exact ghostFlipCluster_compatible u
  rw [h]

/-- Pointwise Edwards–Sokal identity, so it remains valid after conditioning on an arbitrary bond event. -/
theorem fkGhostColor_twoPoint_sum (src dst : E → V) (J : E → ℝ)
    (a : E → Bool) (u v : V) :
    (∑ s : V → Bool, (spin (s u) * spin (s v) : ℝ) * fkJointWeight src dst J a s) =
      fkFreeBondMarginal src dst J a * (if fkIntrinsicConnected src dst a u v then 1 else 0) := by
  by_cases h : fkIntrinsicConnected src dst a u v
  · simp only [h, ite_true, mul_one, fkFreeBondMarginal]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hc : fkColorCompatible src dst a s
    · rw [fkIntrinsicConnected_color_eq hc h]
      cases s v <;> norm_num [spin]
    · simp [fkJointWeight, hc]
  · simp only [h, ite_false, mul_zero]
    let F (s : V → Bool) := (spin (s u) * spin (s v) : ℝ) * fkJointWeight src dst J a s
    let φ : (V → Bool) ≃ (V → Bool) := ⟨ghostFlipCluster src dst a u, ghostFlipCluster src dst a u,
      ghostFlipCluster_involutive src dst a u, ghostFlipCluster_involutive src dst a u⟩
    have hflip (s : V → Bool) : F (φ s) = -F s := by
      change (spin (ghostFlipCluster src dst a u s u) *
        spin (ghostFlipCluster src dst a u s v) : ℝ) *
          fkJointWeight src dst J a (ghostFlipCluster src dst a u s) = _
      have hu : fkIntrinsicConnected src dst a u u := Relation.EqvGen.refl _
      rw [ghostFlipCluster_bond]
      dsimp [F, ghostFlipCluster]
      simp only [hu, ite_true, h, ite_false]
      cases s u <;> cases s v <;> simp [spin]
    have he : (∑ s, F (φ s)) = ∑ s, F s := φ.sum_comp F
    simp_rw [hflip, Finset.sum_neg_distrib] at he
    change (∑ s, F s) = 0
    linarith


variable [Fintype G]

/-- Conditional connection in the actual augmented FK graph. The event
P depends only on physical bonds, whereas the test connection sees all
ghost edges. -/
def fkGhostConditionalConnection (src dst : E → V) (srcG dstG : G → V)
    (J : E → ℝ) (D : G → ℝ) (P : (E → Bool) → Prop) (t : ℝ) (x y : V) : ℝ :=
  let s := Sum.elim src srcG
  let d := Sum.elim dst dstG
  let W := fkFreeBondMarginal s d (fkAddGhostCoupling J D t)
  (∑ a : E ⊕ G → Bool, if P (a ∘ Sum.inl) ∧ fkIntrinsicConnected s d a x y then W a else 0) /
    (∑ a : E ⊕ G → Bool, if P (a ∘ Sum.inl) then W a else 0)

def fkGhostEventProbability (src dst : E → V) (srcG dstG : G → V)
    (J : E → ℝ) (D : G → ℝ) (P : (E → Bool) → Prop) (t : ℝ) : ℝ :=
  let W := fkFreeBondMarginal (Sum.elim src srcG) (Sum.elim dst dstG) (fkAddGhostCoupling J D t)
  (∑ a : E ⊕ G → Bool, if P (a ∘ Sum.inl) then W a else 0) / ∑ a, W a

def fkGhostTiltPartition (src dst : E → V) (srcG dstG : G → V)
    (J : E → ℝ) (D : G → ℝ) (P : (E → Bool) → Prop) (t : ℝ) : ℝ :=
  ∑ z : V → Bool, fkGhostEventSpinWeight src dst J P z *
    Real.exp (t * fkDirectionalEnergy srcG dstG D z)

theorem fkGhostEventProbability_eq_tiltRatio (src dst : E → V) (srcG dstG : G → V)
    (J : E → ℝ) (D : G → ℝ) (P : (E → Bool) → Prop) (t : ℝ) :
    fkGhostEventProbability src dst srcG dstG J D P t =
      fkGhostTiltPartition src dst srcG dstG J D P t /
        fkGhostTiltPartition src dst srcG dstG J D (fun _ => True) t := by
  unfold fkGhostEventProbability fkGhostTiltPartition
  rw [← fkGhostEventMass_eq_tilt src dst srcG dstG J D P,
    ← fkGhostEventMass_eq_tilt src dst srcG dstG J D (fun _ => True)]
  simp only [ite_true]
  rw [mul_div_mul_left _ _ ((Finset.prod_pos fun e _ => Real.exp_pos (t*D e)) : 0 < ∏ e : G, Real.exp (t*D e)).ne']

theorem fkGhostConditionalConnection_eq_tiltMean (src dst : E → V) (srcG dstG : G → V)
    (J : E → ℝ) (D : G → ℝ) (P : (E → Bool) → Prop) (t : ℝ) (x y : V) :
    fkGhostConditionalConnection src dst srcG dstG J D P t x y =
      (∑ z : V → Bool, (spin (z x) * spin (z y)) *
        (fkGhostEventSpinWeight src dst J P z * Real.exp (t*fkDirectionalEnergy srcG dstG D z))) /
      fkGhostTiltPartition src dst srcG dstG J D P t := by
  unfold fkGhostConditionalConnection fkGhostTiltPartition
  let Q := ∏ e : G, Real.exp (t*D e)
  have hQ : Q ≠ 0 := (Finset.prod_pos fun e _ => Real.exp_pos (t*D e)).ne'
  rw [← fkGhostEventMass_eq_tilt src dst srcG dstG J D P]
  have h := fkGhostEventWeightedMass_eq_tilt src dst srcG dstG J D P
    (fun z => spin (z x) * spin (z y)) t
  have hmass :
      (∑ z : V → Bool, spin (z x) * spin (z y) *
        (fkGhostEventSpinWeight src dst J P z * Real.exp (t*fkDirectionalEnergy srcG dstG D z))) =
      Q * ∑ a : E ⊕ G → Bool, if P (a ∘ Sum.inl) ∧
        fkIntrinsicConnected (Sum.elim src srcG) (Sum.elim dst dstG) a x y then
        fkFreeBondMarginal (Sum.elim src srcG) (Sum.elim dst dstG) (fkAddGhostCoupling J D t) a else 0 := by
    have hh :
        (∑ z : V → Bool, spin (z x) * spin (z y) *
          (fkGhostEventSpinWeight src dst J P z * Real.exp (t*fkDirectionalEnergy srcG dstG D z))) =
        ∑ z : V → Bool, spin (z x) * spin (z y) *
          fkGhostEventSpinWeight src dst J P z * Real.exp (t*fkDirectionalEnergy srcG dstG D z) := by
      simp only [mul_assoc]
    rw [hh]
    rw [← h]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    simp_rw [fkGhostColor_twoPoint_sum]
    by_cases hp : P (a ∘ Sum.inl) <;>
      by_cases hc : fkIntrinsicConnected (Sum.elim src srcG) (Sum.elim dst dstG) a x y <;> simp [hp,hc]
  rw [hmass]
  exact (mul_div_mul_left _ _ hQ).symm

private theorem fkGhostTiltPartition_continuous (src dst : E → V) (srcG dstG : G → V)
    (J : E → ℝ) (D : G → ℝ) (P : (E → Bool) → Prop) :
    Continuous (fkGhostTiltPartition src dst srcG dstG J D P) := by
  unfold fkGhostTiltPartition
  exact continuous_finsetSum _ (fun z _ => continuous_const.mul (continuous_id.mul continuous_const).rexp)

/-- Varying the genuine ghost edges changes log failure probability by
the difference of connection means in the conditional and unconditional
FK laws. It is exact on every finite mesh and includes all ghost edges. -/
theorem hasDerivAt_log_fkGhostEventProbability (src dst : E → V) (srcG dstG : G → V)
    (J : E → ℝ) (D : G → ℝ) (P : (E → Bool) → Prop) (t : ℝ)
    (hP : fkGhostTiltPartition src dst srcG dstG J D P t ≠ 0)
    (hAll : fkGhostTiltPartition src dst srcG dstG J D (fun _ => True) t ≠ 0) :
    HasDerivAt (fun s => Real.log (fkGhostEventProbability src dst srcG dstG J D P s))
      (∑ e : G, D e *
        (fkGhostConditionalConnection src dst srcG dstG J D P t (srcG e) (dstG e) -
          fkGhostConditionalConnection src dst srcG dstG J D (fun _ => True) t (srcG e) (dstG e))) t := by
  let F := fkDirectionalEnergy srcG dstG D
  let Z := fkGhostTiltPartition src dst srcG dstG J D
  let W := fkGhostEventSpinWeight src dst J
  have hd (P : (E → Bool) → Prop) (hp : Z P t ≠ 0) :
      HasDerivAt (fun s => Real.log (Z P s))
        (∑ e : G, D e * fkGhostConditionalConnection src dst srcG dstG J D P t (srcG e) (dstG e)) t := by
    have h := hasDerivAt_log_finiteExpTilt (W P) F t hp
    have hEq : (∑ e : G, D e * fkGhostConditionalConnection src dst srcG dstG J D P t (srcG e) (dstG e)) =
        (∑ z : V → Bool, F z * (W P z * Real.exp (t*F z))) / Z P t := by
      simp_rw [fkGhostConditionalConnection_eq_tiltMean]
      change (∑ e : G, D e *
        ((∑ z : V → Bool, (spin (z (srcG e)) * spin (z (dstG e))) *
          (W P z * Real.exp (t*F z))) / Z P t)) = _
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      congr 1
      simp_rw [Finset.mul_sum, show ∀ z, F z * (W P z * Real.exp (t * F z)) =
        ∑ e : G, (D e * spin (z (srcG e)) * spin (z (dstG e))) * (W P z * Real.exp (t * F z)) by
          intro z; conv_lhs => arg 1; unfold F fkDirectionalEnergy
          rw [Finset.sum_mul]]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [hEq]
    exact h
  have h := (hd P hP).sub (hd (fun _ => True) hAll)
  rw [← Finset.sum_sub_distrib] at h
  simp_rw [← mul_sub] at h
  apply h.congr_of_eventuallyEq
  have hc₁ : ContinuousAt (Z P) t := (fkGhostTiltPartition_continuous src dst srcG dstG J D P).continuousAt
  have hc₂ : ContinuousAt (Z (fun _ => True)) t := (fkGhostTiltPartition_continuous src dst srcG dstG J D (fun _ => True)).continuousAt
  filter_upwards [hc₁.eventually_ne hP, hc₂.eventually_ne hAll] with s hs ht
  dsimp only [Pi.sub_apply]
  rw [fkGhostEventProbability_eq_tiltRatio, Real.log_div hs ht]

/-- Every physical event admitting the all-closed configuration has
strictly positive finite tilted mass, including at zero ghost field. -/
theorem fkGhostTiltPartition_pos_of_allClosed (src dst : E → V) (srcG dstG : G → V)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (D : G → ℝ) (P : (E → Bool) → Prop)
    (hP : P (fun _ => false)) (t : ℝ) : 0 < fkGhostTiltPartition src dst srcG dstG J D P t := by
  have hjoint (a : E → Bool) (z : V → Bool) : 0 ≤ fkJointWeight src dst J a z := by
    unfold fkJointWeight
    split_ifs
    · exact fkBondWeight_nonneg _ hJ _
    · rfl
  have hω (z : V → Bool) : 0 < fkJointWeight src dst J (fun _ => false) z := by
    unfold fkJointWeight
    rw [ite_eq_left (show fkColorCompatible src dst (fun _ => false) z by simp [fkColorCompatible])]
    unfold fkBondWeight
    exact Finset.prod_pos (fun e _ => Real.exp_pos _)
  have hW (z : V → Bool) : 0 < fkGhostEventSpinWeight src dst J P z := by
    let W := fun a : E → Bool => if P a then fkJointWeight src dst J a z else 0
    change 0 < ∑ a, W a
    have hb : 0 < W (fun _ => false) := by simpa [W,hP] using hω z
    apply hb.trans_le
    exact Finset.single_le_sum (f := W) (fun a _ => by
      unfold W
      split_ifs
      · exact hjoint a z
      · rfl) (Finset.mem_univ (fun _ => false))
  unfold fkGhostTiltPartition
  exact Finset.sum_pos (fun z _ => mul_pos (hW z) (Real.exp_pos _)) Finset.univ_nonempty

/-- Integrated field-removal identity for a physical event. Unlike a
naive perturbation estimate, this pays only the difference of actual
normalized connection responses. -/
theorem log_fkGhostEventProbability_remove (src dst : E → V) (srcG dstG : G → V)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (D : G → ℝ) (P : (E → Bool) → Prop)
    (hP : P (fun _ => false)) (a b : ℝ) :
    Real.log (fkGhostEventProbability src dst srcG dstG J D P a) -
      Real.log (fkGhostEventProbability src dst srcG dstG J D P b) =
      ∫ t in a..b, ∑ e : G, D e *
        (fkGhostConditionalConnection src dst srcG dstG J D (fun _ => True) t (srcG e) (dstG e) -
          fkGhostConditionalConnection src dst srcG dstG J D P t (srcG e) (dstG e)) := by
  let f := fun t => Real.log (fkGhostEventProbability src dst srcG dstG J D P t)
  let C := fkGhostConditionalConnection src dst srcG dstG J D
  have hpos (P : (E → Bool) → Prop) (hP : P (fun _ => false)) (t : ℝ) :=
    fkGhostTiltPartition_pos_of_allClosed src dst srcG dstG J hJ D P hP t
  have hc (P : (E → Bool) → Prop) (hP : P (fun _ => false)) (x y : V) :
      Continuous (fun t => C P t x y) := by
    dsimp only [C]
    simp_rw [fkGhostConditionalConnection_eq_tiltMean]
    apply Continuous.div _ (fkGhostTiltPartition_continuous _ _ _ _ _ _ _) (fun t => (hpos P hP t).ne')
    apply continuous_finsetSum
    intro z _
    exact continuous_const.mul (continuous_const.mul (continuous_id.mul continuous_const).rexp)
  have hadd (t : ℝ) : HasDerivAt (fun t => -f t) (∑ e : G, D e *
        (C (fun _ => True) t (srcG e) (dstG e) - C P t (srcG e) (dstG e))) t := by
    have h := (hasDerivAt_log_fkGhostEventProbability src dst srcG dstG J D P t
      (hpos P hP t).ne' (hpos (fun _ => True) trivial t).ne').neg
    convert h using 1
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    change D x * (_-_) = -(D x * (_-_))
    ring
  have hcon : Continuous (fun t => ∑ e : G, D e *
        (C (fun _ => True) t (srcG e) (dstG e) - C P t (srcG e) (dstG e))) :=
    continuous_finsetSum _ (fun e _ => continuous_const.mul
      ((hc (fun _ => True) trivial _ _).sub (hc P hP _ _)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hadd t) (hcon.intervalIntegrable a b)
  change f a - f b = _
  rw [h]
  ring

end GhostDerivative

/-- Give the ghost cluster the specified color, leaving all other
clusters untouched. This is defined on all spin assignments. -/
def fkGhostPaint {V E : Type*} (src dst : E → V) (a : E → Bool)
    (u : V) (q : Bool) (s : V → Bool) (x : V) : Bool :=
  if fkIntrinsicConnected src dst a u x then q else s x

theorem fkGhostPaint_ordered {V E : Type*} (src dst : E → V) (a : E → Bool)
    (u : V) (s : V → Bool) :
    fkGhostPaint src dst a u false s ≤ fkGhostPaint src dst a u true s := by
  intro x
  change (if fkIntrinsicConnected src dst a u x then false else s x) ≤
    (if fkIntrinsicConnected src dst a u x then true else s x)
  split_ifs
  · decide
  · exact le_rfl

theorem fkGhostPaint_difference {V E : Type*} (src dst : E → V) (a : E → Bool)
    (u : V) (s : V → Bool) (x : V) :
    (if fkGhostPaint src dst a u false s x = fkGhostPaint src dst a u true s x then
      (0 : ℝ) else 1) =
    if fkIntrinsicConnected src dst a u x then 1 else 0 := by
  by_cases h : fkIntrinsicConnected src dst a u x <;> simp [fkGhostPaint, h]

/-- Painting either color gives exactly its conditional Edwards–Sokal
weight. There is no approximation or probabilistic coupling premise. -/
theorem fkGhostPaint_sum_eq_twice_conditional {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (J : E → ℝ) (a : E → Bool) (u : V)
    (q : Bool) (F : (V → Bool) → ℝ) :
    (∑ s, fkJointWeight src dst J a s * F (fkGhostPaint src dst a u q s)) =
      2 * ∑ s, if s u = q then fkJointWeight src dst J a s * F s else 0 := by
  classical
  let φ : (V → Bool) ≃ (V → Bool) :=
    ⟨ghostFlipCluster src dst a u, ghostFlipCluster src dst a u,
      ghostFlipCluster_involutive src dst a u, ghostFlipCluster_involutive src dst a u⟩
  let G (s : V → Bool) := if s u = q then fkJointWeight src dst J a s * F s else 0
  have hW (s : V → Bool) :
      fkJointWeight src dst J a (φ s) = fkJointWeight src dst J a s :=
    ghostFlipCluster_bond src dst J a u s
  have hφ (s : V → Bool) : φ s u = !s u := by
    change ghostFlipCluster src dst a u s u = !s u
    simp [ghostFlipCluster, show fkIntrinsicConnected src dst a u u from Relation.EqvGen.refl _]
  have ht (s : V → Bool) :
      fkJointWeight src dst J a s * F (fkGhostPaint src dst a u q s) = G s + G (φ s) := by
    by_cases hs : fkColorCompatible src dst a s
    · by_cases hq : s u = q
      · have hp : fkGhostPaint src dst a u q s = s := by
          funext x
          by_cases hx : fkIntrinsicConnected src dst a u x
          · have hc := fkIntrinsicConnected_color_eq hs hx
            simp [fkGhostPaint, hx, ← hq, hc]
          · simp [fkGhostPaint, hx]
        rw [hp]
        have hneq : φ s u ≠ q := by rw [hφ, hq]; cases q <;> decide
        simp [G, hq, hneq]
      · have hq' : (!s u) = q := by cases he : s u <;> cases q <;> simp_all
        have hp : fkGhostPaint src dst a u q s = φ s := by
          funext x
          change fkGhostPaint src dst a u q s x = ghostFlipCluster src dst a u s x
          by_cases hx : fkIntrinsicConnected src dst a u x
          · have hc := fkIntrinsicConnected_color_eq hs hx
            simpa only [fkGhostPaint, ghostFlipCluster, hx, ite_true] using
              hq'.symm.trans (congrArg Bool.not hc)
          · simp [fkGhostPaint, ghostFlipCluster, hx]
        rw [hp]
        have he : φ s u = q := (hφ s).trans hq'
        simp [G, hq, he, hW]
    · have hw : fkJointWeight src dst J a s = 0 := by simp [fkJointWeight, hs]
      simp [G, hw, hW]
  simp_rw [ht]
  rw [Finset.sum_add_distrib, φ.sum_comp G, ← two_mul]

end TFIMCKG
