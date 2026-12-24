module
public import TFIMCKG.OrderedFiniteStripPressure

/-! In the line-free conclusion, even the formal zero-strength ghost
labels can be removed. The observable is taken under the ordinary
unpinned physical Poisson FK law of the rectangle. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology NNReal
set_option maxHeartbeats 350000

variable {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]
variable [Nonempty V]

def orderedPlainMeshNoCross (M : ℕ) (s d : E → V) (J : E → ℝ) (g : ℝ)
    (m : E → Bool) (A B : V → Prop) : ℝ :=
  fkFreeAverage (graphFKSrc (M:=M) s) (graphFKDst d) (graphFKCoupling M J g)
    (fun a => if ¬meshMaskedColumnCross s d m A B a then 1 else 0)

omit [Fintype H] [Nonempty V] in
theorem orderedPlainMeshNoCross_eq_pinned_empty (M : ℕ) (s d : E → V) (J : E → ℝ) (g : ℝ)
    (m : E → Bool) (A B : V → Prop) :
    orderedPlainMeshNoCross M s d J g m A B =
      fkPinnedEventProbability (graphFKSrc s) (graphFKDst d)
        (graphPinColumns M ∅) (graphPinColumns M ∅)
        (graphFKCoupling M J g) (fun a => ¬meshMaskedColumnCross s d m A B a) := by
  classical
  let S := graphFKSrc (M:=M) s
  let D := graphFKDst (M:=M) d
  let K := graphFKCoupling (V:=V) M J g
  have h0 : (graphPinColumns M (∅ : Finset V)) = ∅ := by simp [graphPinColumns]
  have hw (a : GraphFKEdge V E M → Bool) :
      fkPinnedBondWeight S D ∅ ∅ K true a = fkFreeBondMarginal S D K a := by
    unfold fkPinnedBondWeight fkFreeBondMarginal
    apply Finset.sum_congr (by ext z; simp)
    intro z _
    simp [fkPins]
  unfold orderedPlainMeshNoCross fkFreeAverage fkFreePartition fkPinnedEventProbability
  rw [h0]
  apply congrArg₂ (· / ·)
  · apply Finset.sum_congr (by ext z; simp)
    intro a _
    by_cases ha : meshMaskedColumnCross s d m A B a
    · simp [ha]
    · simpa only [ha,not_false_eq_true,ite_true,mul_one] using (hw a).symm
  · apply Finset.sum_congr (by ext z; simp)
    intro a _
    exact (hw a).symm

omit [Nonempty V] in
theorem orderedGhostMeshNoCross_zero_eq_plain (M : ℕ) (s d : E → V) (line : H → V)
    (J : E → ℝ) (D : H → ℝ) (g : ℝ) (m : E → Bool) (A B : V → Prop) :
    ghostMeshLineNoCross M s d line J D g m A B 0 =
      orderedPlainMeshNoCross M s d J g m A B := by
  rw [orderedGhostMeshNoCross_eq_freeAverage]
  have hK : ghostTrotterStrength (V:=V) M J g (fun u => 0*D u) =
      Sum.elim (graphFKCoupling M J g) (fun _ => 0) := by
    funext e
    rcases e with e|⟨k,t⟩
    · rfl
    · simp [ghostTrotterStrength]
  have hs : Sum.elim (Sum.inl ∘ graphFKSrc (M:=M) s)
      (fun e : H × Fin (M+1) => (Sum.inl (line e.1,e.2) : GhostTrotterVertex V M)) =
      ghostTrotterSrc s line := by funext e; cases e <;> rfl
  have hd : Sum.elim (Sum.inl ∘ graphFKDst (M:=M) d)
      (fun _ : H × Fin (M+1) => (Sum.inr () : GhostTrotterVertex V M)) =
      ghostTrotterDst d := by funext e; cases e <;> rfl
  rw [hK,←hs,←hd]
  unfold orderedPlainMeshNoCross
  exact orderedFKFreeAverage_zero_extension (V:=GraphFKVertex V M) (U:=Unit)
    (E:=GraphFKEdge V E M) (G:=H × Fin (M+1))
    (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    (fun e => .inl (line e.1,e.2)) (fun _ => .inr ())
    (fun a => if ¬meshMaskedColumnCross s d m A B a then 1 else 0)

section Plain
variable [MeasurableSpace (E ⊕ V)]
variable [MeasurableSingletonClass (E ⊕ V)]

def orderedPlainContinuumNoCross (s d : E → V) (J : E → ℝ) (g : ℝ) (m : E → Bool)
    (A B : V → Prop) (hJ : ∀ e, 0 ≤ J e) (hg : 0 ≤ g) : ℝ :=
  commonPoissonFKMean (graphPoissonPhysicalLaw J hJ g hg)
    (circleGraphUnpinnedClusters s d ∅ ∅)
    (fun w => if ¬circleMaskedColumnCross s d m A B ∅ w then 1 else 0)

omit [Fintype H] in
theorem orderedPlainMeshNoCross_tendsto (s d : E → V) (J : E → ℝ) (g : ℝ) (m : E → Bool)
    (A B : V → Prop) (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g) :
    Tendsto (fun M => orderedPlainMeshNoCross M s d J g m A B) atTop
      (𝓝 (orderedPlainContinuumNoCross s d J g m A B hJ hg.le)) := by
  let R := graphPoissonTotalIntensity (V:=V) J hJ g hg.le
  let P (c : E ⊕ V) := graphPoissonMarkIntensity J hJ g hg.le c / R
  have hR : 0 < R := by
    let x : V := Classical.choice ‹Nonempty V›
    have hx := Finset.single_le_sum (s := (Finset.univ : Finset (E ⊕ V)))
      (f := graphPoissonMarkIntensity J hJ g hg.le) (fun _ _ => zero_le)
      (Finset.mem_univ (.inr x))
    exact (show 0 < (⟨g,hg.le⟩ : ℝ≥0) from hg).trans_le hx
  have hP : ∑ i, P i = 1 := by
    simp only [P,div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hR.ne'
  have he (c : E ⊕ V) : R*P c = graphPoissonMarkIntensity J hJ g hg.le c := by
    simp [P,mul_div_assoc',mul_comm,mul_div_cancel_right₀ _ hR.ne']
  have hS (e : E) : (R:ℝ)*(P (.inl e):ℝ) = 2*J e := by
    rw [← NNReal.coe_mul,he]
    rfl
  have hT (x : V) : (R:ℝ)*(P (.inr x):ℝ) = g := by
    rw [← NNReal.coe_mul,he]
    rfl
  have h := (graphPinnedMesh_noCross_tendsto_circle s d J hJ g hg ∅ ∅
    m A B R P hP hS hT ∅ (by simp)).congr (fun M =>
      (orderedPlainMeshNoCross_eq_pinned_empty M s d J g m A B).symm)
  simpa [orderedPlainContinuumNoCross,graphPoissonPhysicalLaw,R,P] using h

variable [MeasurableSpace ((E ⊕ H) ⊕ (V ⊕ Unit))]
variable [MeasurableSingletonClass ((E ⊕ H) ⊕ (V ⊕ Unit))]

/-- After passing the exact mesh law through both fixed-domain limits,
zero ghost strength leaves the true *unpinned, no-ghost* strip law. -/
theorem orderedGhostContinuumNoCross_zero_eq_plain (s d : E → V) (line : H → V)
    (J : E → ℝ) (D : H → ℝ) (g : ℝ) (m : E → Bool) (A B : V → Prop)
    (hJ : ∀ e, 0 ≤ J e) (hD : ∀ e, 0 ≤ D e) (hg : 0 < g) :
    ghostContinuumLineNoCross s d line J D g m A B 0 hJ hD hg.le le_rfl =
      orderedPlainContinuumNoCross s d J g m A B hJ hg.le := by
  apply tendsto_nhds_unique (ghostMeshLineNoCross_tendsto_continuum s d line J D g m A B 0 hJ hD hg le_rfl)
  exact (orderedPlainMeshNoCross_tendsto s d J g m A B hJ hg).congr
    (fun M => (orderedGhostMeshNoCross_zero_eq_plain M s d line J D g m A B).symm)

end Plain
section PlainRectangle
open scoped Interval
variable {n h N H₀ x₀ y₀ r : ℕ}
variable [MeasurableSpace (RectPinEdge n (h+1) ⊕ RectPinVertex n (h+1))]
variable [MeasurableSingletonClass (RectPinEdge n (h+1) ⊕ RectPinVertex n (h+1))]
variable [MeasurableSpace ((OrderedRectBond n h ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite n h ⊕ Unit))]
variable [MeasurableSingletonClass ((OrderedRectBond n h ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite n h ⊕ Unit))]
variable [MeasurableSpace ((OrderedRectBond N H₀ ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite N H₀ ⊕ Unit))]
variable [MeasurableSingletonClass ((OrderedRectBond N H₀ ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite N H₀ ⊕ Unit))]
variable [MeasurableSpace (OrderedRectBond N H₀ ⊕ OrderedRectSite N H₀)]
variable [MeasurableSingletonClass (OrderedRectBond N H₀ ⊕ OrderedRectSite N H₀)]

/-- The finite-strip estimate as an observable of the actual unpinned
ambient rectangle with no auxiliary field or ghost labels. -/
theorem orderedPlainCollaredIntrinsicStrip_exponential (hx : x₀+n < N) (hx₀ : 0 < x₀)
    (hy : y₀+h+r < H₀) (hy₀ : r < y₀)
    (p q : ℕ) (hp : r < p) (hpq : p < q) (hq : q+r < h)
    (K g a m : ℝ) (hA : 0 ≤ a) (hAK : a < K) (hg : 0 < g) (hm : 0 < m)
    (hmag : ∀ k ∈ Set.Icc a K, ∀ x (i : ℕ), i ≤ (h+1)+1 →
      m < rectPinMean n (h+1) k g (rectPinColumn n (h+1) x i))
    (hI : (∫ t in (0:ℝ)..K, orderedCanonicalLineResponse r K g t) ≤ (2*m^2*(K-a))/8)
    (hSide : 4*K*((h+1:ℕ):ℝ) ≤ (2*m^2*(K-a))*((n:ℝ)+1)/4)
    (hWide : (4*(r:ℝ))*K ≤ (2*m^2*(K-a))*((n:ℝ)+1)/4) :
    orderedPlainContinuumNoCross (@orderedRectBondSrc N H₀) (@orderedRectBondDst N H₀)
      (fun _ => K) g (orderedRectStripMask x₀ (x₀+n) (y₀+p) (y₀+q))
      (orderedCollaredTerminal n N H₀ x₀ y₀ p) (orderedCollaredTerminal n N H₀ x₀ y₀ q)
      (fun _ => hA.trans hAK.le) hg.le ≤ Real.exp (-(2*m^2*(K-a))*((n:ℝ)+1)/4) := by
  have he := orderedCollaredIntrinsicStrip_exponential hx hx₀ hy hy₀ p q hp hpq hq K g a m
    hA hAK hg hm hmag hI hSide hWide
  dsimp only at he
  unfold orderedRectFieldNoCross at he
  rw [orderedGhostContinuumNoCross_zero_eq_plain _ _ _ _ _ _ _ _ _ _ _ hg] at he
  exact he

end PlainRectangle
end TFIMCKG
