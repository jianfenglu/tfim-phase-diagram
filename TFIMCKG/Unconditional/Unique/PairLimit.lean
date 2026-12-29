module

public import TFIMCKG.Unconditional.Unique.Stable

/-!
# Fixed-volume two-point probabilities

The common physical Poisson sample gives eventual agreement for intrinsic
pairs and for hits on the pinned boundary. The latter connects the two
endpoints in the collapsed graph precisely when both hit the halo.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Unique
open MeasureTheory Filter
open scoped Classical Topology
attribute [local instance] orderedFKCenteredTag_measurableSpace

private theorem stable_eventual (R : ℕ)
    (w : PoissonIIDMarks ((OrderedRectBond (2*R) (2*R) ⊕ Site (2*R+1)) × ℝ))
    (hw : ∀ j : Fin w.1, (w.2 j).2 ∈ Set.Ico (0:ℝ) 1)
    (A : ∀ M, (Edges R M → Bool) → Prop) (b : Bool)
    (ha : ∀ᶠ M in atTop, @decide (A M (graphPoissonSampleOpen w.2 M))
      (Classical.propDecidable _) = b) :
    ∀ᶠ M in atTop, A M (graphPoissonSampleOpen w.2 M) ↔
      ∀ᶠ n in atTop, A (orderedFKDyadicMeshSize n)
        (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag R)
          (orderedFKAmbientDyadicReadout R w)) n) := by
  have he : orderedFKDyadicRestrict (orderedFKCenteredTag R) (orderedFKAmbientDyadicReadout R w) =
      orderedFKDyadicOpenCode id orderedFKTagIsDeath w := by
    funext z
    exact orderedFKAmbientDyadicReadout_registered R w (orderedFKCenteredTag R z.1,z.2) z.1 rfl
  have ht : Tendsto orderedFKDyadicMeshSize atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    have := n.lt_two_pow_self
    unfold orderedFKDyadicMeshSize
    omega
  have h : ∀ᶠ M in atTop, A M (graphPoissonSampleOpen w.2 M) ↔ b = true :=
    ha.mono fun _ hM => by rw [← hM, decide_eq_true_eq]
  simp only [he, orderedFKDyadicCodeMeshOpen_physical w hw]
  filter_upwards [h] with M hm
  exact hm.trans ((eventually_congr (ht.eventually h)).trans eventually_const).symm

private theorem stable_trace (R : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (P : Set (Site (2*R+1))) (Q : Finset ℝ) (hQ : ∀ t ∈ Q, t ∈ Set.Ico (0:ℝ) 1) :
    ∀ᵐ w ∂Base R K g hK hg, ∀ᶠ M in atTop,
      orderedMeshPinnedTrace M orderedRectBondSrc orderedRectBondDst P Q (graphPoissonSampleOpen w.2 M) =
      orderedCirclePinnedTrace orderedRectBondSrc orderedRectBondDst P Q w := by
  let _ := orderedFKCenteredTag_measurableSingleton R
  let J := fun _ : OrderedRectBond (2*R) (2*R) => K
  let rate := graphPoissonTotalIntensity (V := Site (2*R+1)) J (fun _ => hK) g hg.le
  let p := orderedGraphPhysicalTagMass (V := Site (2*R+1)) J (fun _ => hK) g hg
  have hp := orderedGraphPhysicalTagMass_sum (V := Site (2*R+1)) J (fun _ => hK) g hg
  exact orderedPoisson_pinnedTrace_eventually _ _ P rate p hp Q hQ

private theorem stable_pair (R : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (p q : OrderedContinuumFKPoint) (x y : Site (2*R+1))
    (hx : orderedCenteredPhysicalSite R x = p.1) (hy : orderedCenteredPhysicalSite R y = q.1) :
    ∀ᵐ w ∂Base R K g hK hg, ∀ᶠ M in atTop,
      fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (graphPoissonSampleOpen w.2 M)
        (x, halfOpenCircleCell M p.2.val) (y, halfOpenCircleCell M q.2.val) ↔
      orderedFKAmbientDyadicReadout R w ∈ orderedFKAmbientInsideConnection R p q := by
  let Q : Finset ℝ := {p.2.val,q.2.val}
  let X : CircleGraphQuery (Site (2*R+1)) Q := (x, ⟨p.2.val, by simp [Q]⟩)
  let Y : CircleGraphQuery (Site (2*R+1)) Q := (y, ⟨q.2.val, by simp [Q]⟩)
  have hQ (t : ℝ) (ht : t ∈ Q) : t ∈ Set.Ico (0:ℝ) 1 := by
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact p.2.property
    · exact q.2.property
  rw [orderedFKAmbientInsideConnection_eq_registered R p q x y hx hy]
  filter_upwards [base_full R K g hK hg, stable_trace R K g hK hg ∅ Q hQ] with w hw ht
  refine stable_eventual R w hw (fun M ω =>
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) ω
      (x, halfOpenCircleCell M p.2.val) (y, halfOpenCircleCell M q.2.val))
    ((orderedCirclePinnedTrace orderedRectBondSrc orderedRectBondDst ∅ Q w).1 X Y) ?_
  filter_upwards [ht] with M hM
  exact congrArg (fun T : OrderedFKColorTrace (CircleGraphQuery (Site (2*R+1)) Q) => T.1 X Y) hM


private theorem stable_hit (r : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (p : OrderedContinuumFKPoint) (x : Site (2*r+1)) :
    ∀ᵐ w ∂Base (r+1) K g hK hg, ∀ᶠ M in atTop,
      orderedFKWindowPointColumnMesh orderedRectBondSrc orderedRectBondDst
        (orderedCenteredHaloPinned r (r+1))
        (orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl x)) p.2.val
        (graphPoissonSampleOpen w.2 M) ↔
      orderedFKAmbientDyadicReadout (r+1) w ∈ orderedFKAmbientHaloFixedHit r x p.2.val := by
  let R := r+1
  let P := orderedCenteredHaloPinned r R
  let Q : Finset ℝ := {p.2.val}
  let u := orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl x)
  let X : CircleGraphQuery (Site (2*R+1)) Q := (u, ⟨p.2.val, by simp [Q]⟩)
  have hQ (t : ℝ) (ht : t ∈ Q) : t ∈ Set.Ico (0:ℝ) 1 :=
    (Finset.mem_singleton.mp ht).symm ▸ p.2.property
  filter_upwards [base_full R K g hK hg, stable_trace R K g hK hg P Q hQ] with w hw ht
  refine stable_eventual R w hw (fun _ ω =>
    orderedFKWindowPointColumnMesh orderedRectBondSrc orderedRectBondDst P u p.2.val ω)
    ((orderedCirclePinnedTrace orderedRectBondSrc orderedRectBondDst P Q w).2 X) ?_
  filter_upwards [ht] with M hM
  exact congrArg (fun T : OrderedFKColorTrace (CircleGraphQuery (Site (2*R+1)) Q) => T.2 X) hM

def meshPair (R : ℕ) (K g : ℝ) {T : ℕ → Type} [∀ M, Fintype (T M)]
    (π : ∀ M, Nodes R M → T M) (p q : OrderedContinuumFKPoint)
    (x y : Site (2*R+1)) (M : ℕ) : ℝ :=
  let s := π M ∘ graphFKSrc orderedRectBondSrc
  let d := π M ∘ graphFKDst orderedRectBondDst
  fkFreeAverage s d (graphFKCoupling M (fun _ => K) g)
    (fun ω => if fkIntrinsicConnected s d ω
      (π M (x, halfOpenCircleCell M p.2.val)) (π M (y, halfOpenCircleCell M q.2.val)) then 1 else 0)

theorem free_pair (R : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (p q : OrderedContinuumFKPoint) (x y : Site (2*R+1))
    (hx : orderedCenteredPhysicalSite R x = p.1) (hy : orderedCenteredPhysicalSite R y = q.1) :
    Tendsto (meshPair R K g (T := Nodes R) (fun _ => id) p q x y) atTop
      (𝓝 ((orderedFKAmbientFreeDyadicLaw R K hK g hg).real
        (orderedFKAmbientInsideConnection R p q))) :=
  free_limit R K g hK hg _ _ (orderedFKAmbientInsideConnection_measurable R p q)
    (stable_pair R K g hK hg p q x y hx hy)

theorem wired_pair (r : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (p q : OrderedContinuumFKPoint) (x y : Site (2*r+1))
    (hx : orderedCenteredPhysicalSite r x = p.1) (hy : orderedCenteredPhysicalSite r y = q.1) :
    Tendsto (meshPair (r+1) K g (T := fun M => OrderedWireQuotientVertex (pins r M))
        (collapse r) p q (orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl x))
          (orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl y))) atTop
      (𝓝 ((orderedFKAmbientWiredShellDyadicLaw r K hK g hg).real
        (orderedFKAmbientHaloUpperPair r p q x y))) := by
  let h := Nat.lt_succ_self r
  let X := orderedCenteredDLRVertexEquiv h (.inl x)
  let Y := orderedCenteredDLRVertexEquiv h (.inl y)
  have hx' := (orderedCenteredDLR_innerPhysical h x).trans hx
  have hy' := (orderedCenteredDLR_innerPhysical h y).trans hy
  refine wired_limit r K g hK hg _ _
    (orderedFKAmbientHaloUpperPair_measurable r p q x y) ?_
  filter_upwards [stable_pair (r+1) K g hK hg p q X Y hx' hy',
    stable_hit r K g hK hg p x, stable_hit r K g hK hg q y] with w hw h₁ h₂
  filter_upwards [hw, h₁, h₂] with M hM ha hb
  have hn : (pins r M).Nonempty := by
    obtain ⟨z,hz⟩ := orderedCenteredHaloPinned_nonempty h
    exact ⟨(z,0),hz⟩
  exact (orderedWireCollapse_connected_iff _ _ _ _ hn _ _).trans
    (or_congr hM (and_congr ha hb))

end TFIMCKG.Unique
