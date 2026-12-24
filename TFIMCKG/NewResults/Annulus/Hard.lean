module

public import TFIMCKG.NewResults.Annulus.Bias
public import TFIMCKG.NewResults.Tile.Hard

/-!
# Long arm tests on the periodic host

Appendix J.8.1, L5287–5294. Pull back the torus configuration by a
chosen placement of one arm. This is a test on real, internal bonds
of that rectangle even if the graph outside it is completely open.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter FourTiles
open scoped Classical

variable {w n : ℕ} [NeZero w] [NeZero n] (a b M : ℕ) (z : CylinderVertex w n)
    (i : Fin 4) [NeZero (a+b+a)] {K g : ℝ}

def armTest (U : CylinderMeshEdge w n M → Bool) : Prop :=
  plusArmCrossing a b M (inside (U ∘ elbowEdge a b M z) i)

def armTestFailure (K g : ℝ) :=
  fkFreeAverage (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (graphFKCoupling M (cylinderCoupling K K K) g)
    (fun U => @ite ℝ (¬ armTest a b M z i U) (Classical.propDecidable _) 1 0)

theorem armTestFailure_nonneg (hK : 0 ≤ K) (hg : 0 < g) :
    0 ≤ armTestFailure a b M z i K g := by
  have hJ := graphFKCoupling_nonneg (V := CylinderVertex w n) M _ g hg
    (cylinderCoupling_nonneg (w := w) (h := n) hK hK hK)
  refine div_nonneg (Finset.sum_nonneg fun U _ =>
    mul_nonneg (fkFreeBondMarginal_nonneg _ _ _ hJ U) ?_) (fkFreePartition_pos _ _ _ hJ).le
  dsimp only
  split <;> simp

theorem armTestFailure_le (hK : 0 ≤ K) (hg : 0 < g)
    (hw : 4*(a+b+a)+4 ≤ w) (hn : 4*(a+b+a)+4 ≤ n) :
    armTestFailure a b M z i K g ≤ plusArmFailure a b M K g i := by
  let G (U : ElbowEdge a b M → Bool) :=
    @ite ℝ (¬ plusArmCrossing a b M (inside U i)) (Classical.propDecidable _) 1 0
  have hm : Antitone G := by
    intro U V h
    have ha : plusArmCrossing a b M (inside U i) → plusArmCrossing a b M (inside V i) :=
      plusArmCrossing_mono a b M (fun e => h (.inl (i,e)))
    unfold G
    split_ifs <;> first | exact le_rfl | exact zero_le_one | tauto
  exact fkFreeAverage_active_le (elbowSrc a b M) (elbowDst a b M)
    (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (elbowVertex a b M z hw hn) (elbowEdge a b M z)
    (elbowWithTime a b M) (elbowEdge_injOn_allTime a b M z hw hn)
    (graphFKCoupling_nonneg M _ g hg (cylinderCoupling_nonneg hK hK hK))
    (elbowCoupling_zero a b M K g) (elbowCoupling_eq a b M z K g)
    (fun j hj => (elbowEdge_endpoints_allTime a b M z hw hn j hj).2) G hm
    (fun U => by unfold G; split <;> simp)

/-- Failure at every fixed aspect supplies arbitrarily large witnesses.
For each witness width one can still refine the mesh arbitrarily far.
The chosen error is uniform over all placements on all fitting tori. -/
theorem critical_frequent_arm_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) (h : ¬ AnnularOddBound (tfimThermalCriticalCoupling g) g)
    {T : ℕ} (hT : 2 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ b : ℕ in atTop, ∃ᶠ M : ℕ in atTop, ∀ [NeZero (T*b+b+T*b)]
      {w n : ℕ} [NeZero w] [NeZero n],
      4*(T*b+b+T*b)+4 ≤ w → 4*(T*b+b+T*b)+4 ≤ n →
      ∀ (z : CylinderVertex w n) (i : Fin 4),
        armTestFailure (T*b) b M z i (tfimThermalCriticalCoupling g) g < ε := by
  obtain ⟨η,hη,he⟩ := critical_elbow_arm_of_inputs hBG g hg (show 1 ≤ T by omega)
  contrapose! h
  refine ⟨T,hT,η*ε^4,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with b h hb
  filter_upwards [h,he b hb] with M hm hm' inst
  obtain ⟨_,w,n,iw,in',hw,hn,z,i,hi⟩ := hm
  have hu := hi.trans (armTestFailure_le _ _ _ z i
    (tfim_thermalCriticalCoupling_pos hg.le).le hg hw hn)
  have hq := (pow_le_pow_left₀ hε.le hu 4).trans ((hm' i).1.trans (hm' i).2)
  exact (le_inv_mul_iff₀ hη).mp hq

/-- The aspect in L5292–5294. One can impose further eventually-true
tests at the outer and inner filters independently. -/
theorem critical_frequent_square_arm_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) (h : ¬ AnnularOddBound (tfimThermalCriticalCoupling g) g)
    {T : ℕ} (hT : 2 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ b : ℕ in atTop, ∃ᶠ M : ℕ in atTop, ∀ [NeZero (T*b+b+T*b)] [NeZero (12*T*b)]
      (z : CylinderVertex (12*T*b) (12*T*b)) (i : Fin 4),
        armTestFailure (T*b) b M z i (tfimThermalCriticalCoupling g) g < ε := by
  apply ((critical_frequent_arm_of_inputs hBG g hg h hT hε).and_eventually
    (eventually_ge_atTop 1)).mono
  rintro b ⟨h,hb⟩
  have hs : 4*(T*b+b+T*b)+4 ≤ 12*T*b := by
    rw [mul_assoc]
    have := Nat.mul_le_mul_right b hT
    omega
  exact h.mono fun M hm _ _ z i => hm hs hs z i

end TFIMCKG
