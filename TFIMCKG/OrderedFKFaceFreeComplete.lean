module
public import TFIMCKG.OrderedFKFaceScaleFit
public import TFIMCKG.OrderedFKRectFaceExponential

/-! The free-boundary exposed-face conclusion for all admissible
height and width scales, derived from the original wide-strip
equilibrium suppliers. No no-contact probability is assumed here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Interval Topology

theorem orderedRectFaceInterval_card {N : ℕ} (left a : ℕ) (h : left+a ≤ N+1) :
    (orderedRectFaceInterval (N:=N) left a).card = a := by
  let f : Fin a ↪ Fin (N+1) :=
    ⟨fun j => ⟨left+j.val,by have := j.isLt; omega⟩,
    fun i j e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩
  have he : orderedRectFaceInterval (N:=N) left a = Finset.univ.map f := by
    ext z
    constructor
    · intro hz
      have hZ := (Finset.mem_filter.mp hz).2
      refine Finset.mem_map.mpr ⟨⟨z.val-left,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
      change left+(z.val-left) = z.val
      omega
    · rintro hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change left ≤ left+j.val ∧ left+j.val < left+a
      have hj := j.isLt
      omega
  rw [he]
  simp

theorem orderedCircleFaceArmFailure_le_one {V E : Type*} [Fintype V] [Fintype E] [Nonempty V]
    [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)]
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g) (A B : V → Prop) :
    orderedCircleFaceArmFailure s d J hJ g hg.le A B ≤ 1 := by
  apply le_of_tendsto_of_tendsto' (orderedMeshFaceArmFailure_tendsto s d J hJ g hg A B) tendsto_const_nhds
  intro M
  have hH := graphFKCoupling_nonneg M J g hg hJ (V := V)
  unfold orderedMeshFaceArmFailure fkFreeAverage
  apply (div_le_one (fkFreePartition_pos _ _ _ hH)).mpr
  unfold fkFreePartition
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_of_le_one_right (fkFreeBondMarginal_nonneg _ _ _ hH _)
  change (if ¬orderedMeshFaceArmAsCross s d A B w then (1:ℝ) else 0) ≤ 1
  split <;> norm_num

/-- Uniform free-subrectangle exposed-face bound, including short
heights and short intervals. The only model inputs are those of
the previously verified collared-strip equilibrium estimate. -/
theorem orderedFKRectFreeFace_exponential
    (r : ℕ) (K g u m : ℝ) (hA : 0 ≤ u) (hAK : u < K) (hg : 0 < g) (hm : 0 < m)
    (hmag : ∀ n h : ℕ, ∀ k ∈ Set.Icc u K, ∀ x (i : ℕ), i ≤ h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i))
    (hI : (∫ t in (0:ℝ)..K, orderedCanonicalLineResponse r K g t) ≤ (2*m^2*(K-u))/8) :
    ∃ A : ℕ, ∃ c C : ℝ, 1 ≤ A ∧ 0 < c ∧
      ∀ (N H t a left : ℕ)
      (μ : MeasurableSpace (OrderedRectBond N H ⊕ OrderedRectSite N H))
      (_ : @MeasurableSingletonClass (OrderedRectBond N H ⊕ OrderedRectSite N H) μ),
      0 < a → a ≤ t → A*t ≤ left → left+A*t ≤ N → A*t ≤ H →
      orderedCircleFaceArmFailure (@orderedRectBondSrc N H) (@orderedRectBondDst N H) (fun _ => K)
        (fun _ => hA.trans hAK.le) g hg.le (· ∈ orderedRectBottomSources (orderedRectFaceInterval left a))
        (· ∈ orderedRectRowBand t 0 (N+1)) ≤ C*Real.exp (-c*(a:ℝ)) := by
  let d := 2*r+2
  let c₀ := (2*m^2*(K-u))/8
  have hK : 0 < K := hA.trans_lt hAK
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  obtain ⟨A,hA₁,hUpper⟩ := orderedFKRectFace_upperNoContact_scaleFit r K g u m hA hAK hg hm hmag hI
  obtain ⟨c,a₀,hc,hArm⟩ := orderedFKRectFace_exponential_from_upper d (by dsimp [d]; omega)
    K g c₀ 1 hK hg hc₀ zero_le_one
  let B := (d:ℝ)+max a₀ 0
  let C := max 3 (Real.exp (c*B))
  refine ⟨A,c,C,hA₁,hc,?_⟩
  intro N H t a left μ hμ ha hat hL hR hH
  let := μ
  let := hμ
  let U := orderedRectFaceInterval (N:=N) left a
  let T := orderedRectRowBand (n:=N) (h:=H) t 0 (N+1)
  have htA : t ≤ A*t := by
    simpa only [one_mul] using Nat.mul_le_mul_right t hA₁
  have haFit : left+a ≤ N+1 := by omega
  have hCard : U.card = a := orderedRectFaceInterval_card left a haFit
  by_cases hGood : d < t ∧ a₀ ≤ (a:ℝ)
  · have hd : d ≤ H := by omega
    have hDisj : Disjoint (U.map (orderedRectFaceEmbed hd)) T := by
      apply Finset.disjoint_left.mpr
      intro z hz hT
      rw [orderedRectFaceInterval_map] at hz
      have hz₀ := (Finset.mem_filter.mp hz).2.1
      have hz₁ := (Finset.mem_filter.mp hT).2.1
      omega
    have hUp := hUpper N H t a left hd μ hμ hGood.1 ha hat hL hR hH
    have hup' : orderedPlainContinuumNoCross orderedRectBondSrc orderedRectBondDst (fun _ => K) g
        (orderedRectFaceOldMask N H d) (· ∈ U.map (orderedRectFaceEmbed hd))
        (· ∈ T) (fun _ => hK.le) hg.le ≤ 1*Real.exp (-c₀*(U.card:ℝ)) := by
      rw [one_mul,hCard]
      exact hUp
    have hFinish := hArm N H hd μ hμ U T hDisj (by rw [hCard]; exact hGood.2) hup'
    rw [hCard] at hFinish
    exact hFinish.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; norm_num)
      (Real.exp_pos _).le)
  · have haB : (a:ℝ) ≤ B := by
      dsimp [B]
      by_cases ht : d < t
      · have hsmall : (a:ℝ) ≤ a₀ := le_of_lt (lt_of_not_ge fun h => hGood ⟨ht,h⟩)
        have hn : 0 ≤ (d:ℝ) := by positivity
        linarith only [hsmall,le_max_left a₀ (0:ℝ),hn]
      · have had : a ≤ d := by omega
        have h := (show (a:ℝ) ≤ (d:ℝ) by exact_mod_cast had)
        linarith only [h,le_max_right a₀ (0:ℝ)]
    have he : 1 ≤ C*Real.exp (-c*(a:ℝ)) := by
      calc
        1 = Real.exp (c*(a:ℝ))*Real.exp (-c*(a:ℝ)) := by rw [← Real.exp_add]; ring_nf; rw [Real.exp_zero]
        _ ≤ C*Real.exp (-c*(a:ℝ)) := mul_le_mul_of_nonneg_right
          ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left haB hc.le)).trans (le_max_right _ _))
          (Real.exp_pos _).le
    exact (orderedCircleFaceArmFailure_le_one orderedRectBondSrc orderedRectBondDst
      (fun _ => K) (fun _ => hK.le) g hg _ _).trans he

end TFIMCKG
