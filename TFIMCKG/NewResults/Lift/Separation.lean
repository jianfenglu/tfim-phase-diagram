module

public import TFIMCKG.NewResults.Lift.Donor
public import TFIMCKG.NewResults.Lift.RectPrimitive
public import TFIMCKG.NewResults.Lift.Ratio
public import TFIMCKG.NewResults.Lift.Spans

/-!
# The probability cost of two contacts

Appendix J.9.5 and J.10, L5434–5442 and L5467–5504. After fixing an
even first graph the two contact pairs lie above individual spatial
sites. Each member belongs to a component visiting every level of at
least one spatial coordinate. A probability bound uniform over these
single-pair tests costs a factor of eight in the final estimate.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter

def contactFailure (K g : ℝ) (M h n : ℕ)
    (P : GraphFKEdge (CylinderVertex h n) (CylinderEdge h n) M → Bool)
    (u v : GraphFKVertex (CylinderVertex h n) M) :=
  donorMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (graphFKCoupling M (cylinderCoupling K K K) g)
    (fun U => sheetSplit (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (transverseSwap h n M) (P ⊔ U) u v)

variable {K g ε : ℝ} {M h n : ℕ}

/-- No relation between the two contacts needs to be recovered from the donor. -/
theorem liftExceptionMass_le_contactFailure [NeZero h] [NeZero n] (hK : 0 ≤ K)
    (hg : 0 < g) (hε : 0 ≤ ε)
    (ht : ∀ P u v, SpansLevel P u → SpansLevel P v → u.1 = v.1 →
      contactFailure K g M h n P u v ≤ ε) :
    liftExceptionMass K g M h n ≤ 8*ε := by
  have hJ : 0 ≤ graphFKCoupling (V := CylinderVertex h n) M
      (cylinderCoupling (w := h) (h := n) K K K) g :=
    graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK)
  rw [show 8*ε = 4*(2*ε) by ring]
  refine pooledMean_le_donorMass _ _ hJ (by positivity) ?_
  intro P hP he
  obtain ⟨x,hx⟩ := he.1
  obtain ⟨u,v,ha,hb⟩ := liftException_two_contacts _ _ (transverseSwap h n M)
    Prod.fst _ hP he hx (fun _ hQ hq c hc => liftBit_transverseSwap_eq_zero hQ hq (x := c) hc)
  exact donorMass_two_contacts _ _ hJ u v hb fun b =>
    ht P _ _ ((ha b).1.spansLevel hP hx) ((ha b).2.1.spansLevel hP hx) (ha b).2.2

/-- Single-contact failure can be estimated without requiring the first graph to be even. -/
def ContactFailureBound (K g : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
    ∀ P u v, SpansLevel P u → SpansLevel P v → u.1 = v.1 →
      contactFailure K g M h (h*k) P u v ≤ ε

theorem ContactFailureBound.vanish (hK : 0 ≤ K) (hg : 0 < g) (hc : ContactFailureBound K g)
    {k : ℕ} (hk : 1 ≤ k) (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ᶠ M : ℕ in atTop, liftExceptionMass K g M h (h*k) ≤ ε := by
  filter_upwards [hc k hk (ε/8) (by positivity),eventually_ge_atTop 1] with h hh hh'
  have : NeZero h := ⟨by omega⟩
  have : NeZero (h*k) := ⟨(Nat.mul_pos hh' hk).ne'⟩
  filter_upwards [hh] with M hm
  exact (liftExceptionMass_le_contactFailure hK hg (by positivity : 0 ≤ ε/8)
    hm).trans_eq (by ring)

theorem ContactFailureBound.selection (hK : 0 ≤ K) (hg : 0 < g) (hc : ContactFailureBound K g) :
    LiftSelectionBound K g := by
  intro k hk ε hε
  filter_upwards [hc.vanish hK hg hk hε] with h hh
  filter_upwards [hh] with M hm
  exact hm.trans (le_add_of_nonneg_left (Real.exp_pos _).le)

end TFIMCKG
