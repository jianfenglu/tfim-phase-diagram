module
public import TFIMCKG.OrderedFKFaceTileTranslate

/-! Connect the unpinned ordered strip estimate to the actual
prescribed exposed interval. The equilibrium hypotheses are exactly
the strip magnetization and field-removal suppliers, with explicit
integer fit and width conditions. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology

variable {V E : Type*} [Fintype V] [Fintype E] [Nonempty V]

omit [Nonempty V] in
theorem orderedPlainMeshNoCross_le_terminals (M : ℕ) (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g) (mask : E → Bool)
    (A B A' B' : V → Prop) (hA : ∀ x, A x → A' x) (hB : ∀ x, B x → B' x) :
    orderedPlainMeshNoCross M s d J g mask A' B' ≤
      orderedPlainMeshNoCross M s d J g mask A B := by
  let H : GraphFKEdge V E M → ℝ := graphFKCoupling M J g
  have hH := graphFKCoupling_nonneg M J g hg hJ (V := V)
  unfold orderedPlainMeshNoCross fkFreeAverage
  apply div_le_div_of_nonneg_right _ (fkFreePartition_pos _ _ _ hH).le
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (fkFreeBondMarginal_nonneg _ _ _ hH w)
  by_cases h : meshMaskedColumnCross s d mask A B w
  · have hb : meshMaskedColumnCross s d mask A' B' w := by
      obtain ⟨x,y,hx,hy,hxy⟩ := h
      exact ⟨x,y,hA _ hx,hB _ hy,hxy⟩
    simp [h,hb]
  · simp only [h,not_false_eq_true,ite_true]
    split <;> norm_num

theorem orderedPlainContinuumNoCross_le_terminals
    [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)]
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g) (mask : E → Bool)
    (A B A' B' : V → Prop) (hA : ∀ x, A x → A' x) (hB : ∀ x, B x → B' x) :
    orderedPlainContinuumNoCross s d J g mask A' B' hJ hg.le ≤
      orderedPlainContinuumNoCross s d J g mask A B hJ hg.le :=
  le_of_tendsto_of_tendsto'
    (orderedPlainMeshNoCross_tendsto s d J g mask A' B' hJ hg)
    (orderedPlainMeshNoCross_tendsto s d J g mask A B hJ hg)
    (fun M => orderedPlainMeshNoCross_le_terminals M s d J hJ g hg mask A B A' B' hA hB)

theorem orderedCollaredTerminal_eq_rowBand {n N H x₀ y₀ p : ℕ} :
    orderedCollaredTerminal n N H x₀ y₀ p =
      (· ∈ orderedRectRowBand (n:=N) (h:=H) (y₀+p) x₀ (n+1)) := by
  funext z
  apply propext
  unfold orderedCollaredTerminal orderedRectRowBand
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  omega

theorem orderedRectStripMask_rows_le {n h xl xr yl yr : ℕ}
    (e : OrderedRectBond n h) (he : orderedRectStripMask xl xr yl yr e = true) :
    yl ≤ (orderedRectBondSrc e).2.val ∧ yl ≤ (orderedRectBondDst e).2.val := by
  have h := of_decide_eq_true he
  exact ⟨h.1.2.2.1,h.2.2.2.1⟩

/-- Exact source-facing conclusion: the supplied collared ordered
strip estimate gives the exponential no-contact input of the
exposed-face theorem in the prescribed spatial interval. -/
theorem orderedFKRectFace_upperNoContact_from_collared
    {n h N₀ H₀ x₀ y₀ r N H : ℕ}
    [MeasurableSpace (RectPinEdge n (h+1) ⊕ RectPinVertex n (h+1))]
    [MeasurableSingletonClass (RectPinEdge n (h+1) ⊕ RectPinVertex n (h+1))]
    [MeasurableSpace ((OrderedRectBond n h ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite n h ⊕ Unit))]
    [MeasurableSingletonClass ((OrderedRectBond n h ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite n h ⊕ Unit))]
    [MeasurableSpace ((OrderedRectBond N₀ H₀ ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite N₀ H₀ ⊕ Unit))]
    [MeasurableSingletonClass ((OrderedRectBond N₀ H₀ ⊕ OrderedFieldRowIndex n) ⊕ (OrderedRectSite N₀ H₀ ⊕ Unit))]
    [MeasurableSpace (OrderedRectBond N₀ H₀ ⊕ OrderedRectSite N₀ H₀)]
    [MeasurableSingletonClass (OrderedRectBond N₀ H₀ ⊕ OrderedRectSite N₀ H₀)]
    [MeasurableSpace (OrderedRectBond N H ⊕ OrderedRectSite N H)]
    [MeasurableSingletonClass (OrderedRectBond N H ⊕ OrderedRectSite N H)]
    (hx : x₀+n < N₀) (hx₀ : 0 < x₀)
    (hy : y₀+h+r < H₀) (hy₀ : r < y₀)
    (p q : ℕ) (hp : r < p) (hpq : p < q) (hq : q+r < h)
    (a d left : ℕ) (ha : 0 < a) (hw : a ≤ n+1) (hd : d ≤ H) (hP : y₀+p ≤ d)
    (hLeft : x₀+(n+1) ≤ left) (hRight : left+N₀ ≤ N) (hVert : d-(y₀+p)+H₀ ≤ H)
    (K g u m : ℝ) (hA : 0 ≤ u) (hAK : u < K) (hg : 0 < g) (hm : 0 < m)
    (hmag : ∀ k ∈ Set.Icc u K, ∀ x (i : ℕ), i ≤ (h+1)+1 →
      m < rectPinMean n (h+1) k g (rectPinColumn n (h+1) x i))
    (hI : (∫ t in (0:ℝ)..K, orderedCanonicalLineResponse r K g t) ≤ (2*m^2*(K-u))/8)
    (hSide : 4*K*((h+1:ℕ):ℝ) ≤ (2*m^2*(K-u))*((n:ℝ)+1)/4)
    (hWide : (4*(r:ℝ))*K ≤ (2*m^2*(K-u))*((n:ℝ)+1)/4) :
    orderedPlainContinuumNoCross orderedRectBondSrc orderedRectBondDst (fun _ => K) g
      (orderedRectFaceOldMask N H d) (· ∈ (orderedRectFaceInterval left a).map (orderedRectFaceEmbed hd))
      (· ∈ orderedRectRowBand (d-(y₀+p)+(y₀+q)) 0 (N+1)) (fun _ => hA.trans hAK.le) hg.le ≤
      Real.exp (-((2*m^2*(K-u))/8)*(a:ℝ)) := by
  let mask := @orderedRectStripMask N₀ H₀ x₀ (x₀+n) (y₀+p) (y₀+q)
  let c := (2*m^2*(K-u))/4
  have hK : 0 ≤ K := hA.trans hAK.le
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hRef := orderedPlainCollaredIntrinsicStrip_exponential hx hx₀ hy hy₀ p q hp hpq hq
    K g u m hA hAK hg hm hmag hI hSide hWide
  rw [orderedCollaredTerminal_eq_rowBand,orderedCollaredTerminal_eq_rowBand] at hRef
  have hA' : ∀ z : OrderedRectSite N₀ H₀,
      z ∈ orderedRectRowBand (y₀+q) x₀ (n+1) → z ∈ orderedRectRowBand (y₀+q) 0 (N₀+1) := by
    intro z hz
    have hy' := (Finset.mem_filter.mp hz).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy',Nat.zero_le _,by
      simpa only [Nat.zero_add] using z.1.isLt⟩
  have hInc := orderedPlainContinuumNoCross_le_terminals orderedRectBondSrc orderedRectBondDst
    (fun _ => K) (fun _ => hK) g hg mask
    (· ∈ orderedRectRowBand (y₀+p) x₀ (n+1))
    (· ∈ orderedRectRowBand (y₀+q) x₀ (n+1))
    (· ∈ orderedRectRowBand (y₀+p) x₀ (n+1))
    (· ∈ orderedRectRowBand (y₀+q) 0 (N₀+1)) (fun _ hx' => hx') hA'
  have hRef' : orderedPlainContinuumNoCross orderedRectBondSrc orderedRectBondDst (fun _ => K) g mask
      (· ∈ orderedRectRowBand (y₀+p) x₀ (n+1)) (· ∈ orderedRectRowBand (y₀+q) 0 (N₀+1))
      (fun _ => hK) hg.le ≤ Real.exp (-c*((n+1:ℕ):ℝ)) := by
    apply hInc.trans
    apply hRef.trans_eq
    congr 1
    push_cast
    unfold c
    ring
  have hT : y₀+q ≤ H₀ := by omega
  have h := orderedFKRectFace_upperNoContact_of_reference (y₀+p) (y₀+q) x₀ (n+1) a d left
    ha hw hd hP hT hLeft hRight hVert mask (fun e => orderedRectStripMask_rows_le e)
    K g c hK hg hc hRef'
  exact h.trans_eq (by unfold c; congr 1; ring)

end TFIMCKG
