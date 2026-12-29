module
public import TFIMCKG.Unconditional.Upper.Gap
public import TFIMCKG.OrderedFKAmbientHaloTraceWindow
public import TFIMCKG.OrderedFKAmbientHaloUnbounded

/-! # Application to the wired halo law

Fixed tests of the two hits and the wired pair are single bits of one
finite halo word. The physically moving hit limits identify the costs
of losing these two hits in the estimate for the pair. -/

@[expose] public noncomputable section
namespace TFIMCKG.Upper
open Filter MeasureTheory Set
open scoped Classical Topology

private theorem fixed_bit (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (ν : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK g hg ν)
    (b r : ℕ) (p : Bool → OrderedContinuumFKPoint) (x : Bool → Site (2*r+1))
    (hx : ∀ i, orderedCenteredPhysicalSite r (x i) = (p i).1)
    (k : OrderedFKHaloTraceIndex Bool) :
    Tendsto (fun n => (orderedFKAmbientWiredShellDyadicLaw (b+n) K hK g hg).real
      (orderedFKAmbientHaloTraceFamily r p x k)) atTop
      (𝓝 ((ν : Measure OrderedFKAmbientDyadicCode).real
        (orderedFKAmbientHaloTraceFamily r p x k))) := by
  have ht : Tendsto (fun n : ℕ => b+n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat b
  have hw := (ordered_BG_fixedHaloTraceWord_tendsto K g hK hg ν hBG r p x hx
    {a | a k = true}).comp ht
  have he : orderedFKEventWordSet (orderedFKAmbientHaloTraceFamily r p x) {a | a k = true} =
      orderedFKAmbientHaloTraceFamily r p x k := by
    ext z
    simp [orderedFKEventWordSet, orderedFKEventWord]
  rw [he] at hw
  exact hw

theorem fixed_pair_of_inputs (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (ν : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hBG : OrderedBGWiredDyadicPhysicalInput K hK g hg ν)
    (b : ℕ) (p q : OrderedContinuumFKPoint) (x y : ∀ n : ℕ, Site (2*(b+n)+1))
    (hx : ∀ n, orderedCenteredPhysicalSite (b+n) (x n) = p.1)
    (hy : ∀ n, orderedCenteredPhysicalSite (b+n) (y n) = q.1)
    (hMove : Tendsto (fun n => (orderedFKAmbientWiredShellDyadicLaw (b+n) K hK g hg).real
      (orderedFKAmbientHaloUpperPair (b+n) p q (x n) (y n))) atTop
      (𝓝 ((ν : Measure OrderedFKAmbientDyadicCode).real
        (orderedContinuumFKReached orderedFKAmbientInsideConnection p q)))) :
    ∀ᵐ z ∂(ν : Measure OrderedFKAmbientDyadicCode),
      z ∈ orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p →
      z ∈ orderedContinuumFKUnbounded orderedFKAmbientInsideConnection q →
      z ∈ orderedContinuumFKReached orderedFKAmbientInsideConnection p q := by
  let μs (n : ℕ) := orderedFKAmbientWiredShellDyadicLaw (b+n) K hK g hg
  let _ (n : ℕ) : IsProbabilityMeasure (μs n) :=
    orderedFKAmbientWiredShellDyadicLaw_isProbability _ _ _ _ _
  let C (n : ℕ) := orderedFKAmbientInsideConnection (b+n+1) p q
  let A (n : ℕ) := orderedFKAmbientHaloFixedHit (b+n) (x n) p.2.val
  let B (n : ℕ) := orderedFKAmbientHaloFixedHit (b+n) (y n) q.2.val
  have hC : Monotone C :=
    fun _ _ h => orderedFKAmbientInsideConnection_mono_window _ _ (by omega)
  have hA : Antitone A := fun i j hij =>
    orderedFKAmbientHaloFixedHit_subset_of_physical (Nat.add_le_add_left hij b)
      (x i) (x j) _ ((hx i).trans (hx j).symm)
  have hB : Antitone B := fun i j hij =>
    orderedFKAmbientHaloFixedHit_subset_of_physical (Nat.add_le_add_left hij b)
      (y i) (y j) _ ((hy i).trans (hy j).symm)
  have hc : (⋃ n, C n) = orderedContinuumFKReached orderedFKAmbientInsideConnection p q := by
    ext z
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨b+n+1,hn⟩
    · intro h
      obtain ⟨r,hr⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨r,orderedFKAmbientInsideConnection_mono_window _ _ (by omega) hr⟩
  let P (i : Bool) := if i then q else p
  let X (n : ℕ) (i : Bool) := if i then y n else x n
  have hX (n : ℕ) (i : Bool) : orderedCenteredPhysicalSite (b+n) (X n i) = (P i).1 := by
    cases i
    · exact hx n
    · exact hy n
  have hf (j : ℕ) := fixed_bit K g hK hg ν hBG b (b+j) P (X j) (hX j)
  rw [← hc] at hMove
  have h := two_arms (ν : Measure OrderedFKAmbientDyadicCode) μs C A B
    (fun _ => ⟨orderedFKAmbientInsideConnection_measurable _ _ _,
      orderedFKAmbientHaloFixedHit_measurable _ _ _,orderedFKAmbientHaloFixedHit_measurable _ _ _⟩)
    hC hA hB (fun j => hf j (.inl (false,true))) (fun j => hf j (.inr false))
    (fun j => hf j (.inr true)) hMove
    (ordered_BG_movingHaloHit_prob_tendsto_inter K g hK hg ν hBG b p x hx)
    (ordered_BG_movingHaloHit_prob_tendsto_inter K g hK hg ν hBG b q y hy)
  rw [hc] at h
  filter_upwards [h,ordered_BG_wiredAmbientSimpleDecoded K g hK hg ν hBG] with z hz hs hp hq
  exact hz ((orderedFKAmbientHalo_interHit_iff_unbounded b p x hx z hs).mpr hp)
    ((orderedFKAmbientHalo_interHit_iff_unbounded b q y hy z hs).mpr hq)

end TFIMCKG.Upper
