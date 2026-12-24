module
public import TFIMCKG.OrderedFKDyadicDecodeOrder

/-! Each tag has finitely many decoded marks: an occupied bin may split
only while the adjacent mixed second-event is present. Distinct physical
tags have disjoint decoded times almost surely under the same input. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology NNReal

variable {Γ : Type}

theorem orderedFKDecodedTime_cell_occupied {isDeath : Γ→Bool}
    {C : OrderedFKDyadicIndex Γ→Bool} {a : Γ} {t : ℝ}
    (H : t∈orderedFKDecodedTimes isDeath C a) (n i : ℕ) (h : t∈orderedFKDyadicCell n i) :
    C∈orderedFKCodeOccupied isDeath a n i := by
  obtain ⟨j,hj,hcell⟩ := H n
  exact orderedFKDyadicCell_index_unique n j.val i hcell h ▸ hj

private theorem orderedFKDecodedTime_sameCell_next {isDeath : Γ→Bool}
    {C : OrderedFKDyadicIndex Γ→Bool} {a : Γ} {t s : ℝ}
    (ht : t∈orderedFKDecodedTimes isDeath C a) (hs : s∈orderedFKDecodedTimes isDeath C a)
    (n i : ℕ) (hi : i<2^n) (h₀ : t∈orderedFKDyadicCell n i) (h₁ : s∈orderedFKDyadicCell n i)
    (hNo : C∉orderedFKDyadicPairEvent isDeath a a 1 (n+1)) :
    ∃ j : Fin (2^(n+1)),t∈orderedFKDyadicCell (n+1) j.val ∧
      s∈orderedFKDyadicCell (n+1) j.val := by
  rw [orderedFKDyadicCell_children] at h₀ h₁
  have hLt : 2*i<2^(n+1) := by rw [pow_succ]; omega
  have hRt : 2*i+1<2^(n+1) := by rw [pow_succ]; omega
  have hNot := orderedFKCodeOccupied_children_exclusive isDeath C a n i hi hNo
  rcases h₀ with ht₀|ht₁ <;> rcases h₁ with hs₀|hs₁
  · exact ⟨⟨2*i,hLt⟩,ht₀,hs₀⟩
  · exact (hNot ⟨orderedFKDecodedTime_cell_occupied ht _ _ ht₀,
      orderedFKDecodedTime_cell_occupied hs _ _ hs₁⟩).elim
  · exact (hNot ⟨orderedFKDecodedTime_cell_occupied hs _ _ hs₀,
      orderedFKDecodedTime_cell_occupied ht _ _ ht₁⟩).elim
  · exact ⟨⟨2*i+1,hRt⟩,ht₁,hs₁⟩

theorem orderedFKDecodedTime_same_stableCell_eq {isDeath : Γ→Bool}
    {C : OrderedFKDyadicIndex Γ→Bool} {a : Γ} {t s : ℝ}
    (ht : t∈orderedFKDecodedTimes isDeath C a) (hs : s∈orderedFKDecodedTimes isDeath C a)
    (N i : ℕ) (hi : i<2^N) (h₀ : t∈orderedFKDyadicCell N i) (h₁ : s∈orderedFKDyadicCell N i)
    (hNo : ∀ n≥N,C∉orderedFKDyadicPairEvent isDeath a a 1 n) : t=s := by
  have hB (m : ℕ) : ∃ j : Fin (2^(N+m)),t∈orderedFKDyadicCell (N+m) j.val ∧
      s∈orderedFKDyadicCell (N+m) j.val := by
    induction m with
    | zero => exact ⟨⟨i,hi⟩,h₀,h₁⟩
    | succ m ih =>
      obtain ⟨j,hj,hS⟩ := ih
      exact orderedFKDecodedTime_sameCell_next ht hs (N+m) j.val j.isLt hj hS
        (hNo _ (by omega))
  have hWidth (m : ℕ) : |t-s|≤((2:ℝ)⁻¹)^(N+m) := by
    obtain ⟨j,hj,hS⟩ := hB m
    have ht₁ := hj.1
    have ht₂ := hj.2
    have hs₁ := hS.1
    have hs₂ := hS.2
    have he : (((j.val:ℝ)+1)/(2:ℝ)^(N+m))-(j.val:ℝ)/(2:ℝ)^(N+m)=((2:ℝ)⁻¹)^(N+m) := by
      rw [←sub_div,inv_pow]
      simp
    apply abs_le.mpr
    constructor <;> linarith only [ht₁,ht₂,hs₁,hs₂,he]
  have hP : Tendsto (fun m : ℕ=>((2:ℝ)⁻¹)^(N+m)) atTop (𝓝 0) := by
    have hh : Tendsto (fun m : ℕ=>((2:ℝ)⁻¹)^m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [pow_add,mul_zero] using hh.const_mul (((2:ℝ)⁻¹)^N)
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds hP (Eventually.of_forall hWidth)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

theorem orderedFKDecodedTimes_finite {isDeath : Γ→Bool}
    {C : OrderedFKDyadicIndex Γ→Bool} {a : Γ}
    (hNo : ∀ᶠ n in atTop,C∉orderedFKDyadicPairEvent isDeath a a 1 n) :
    (orderedFKDecodedTimes isDeath C a).Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hNo
  let A := orderedFKDecodedTimes isDeath C a
  let f (t : ℝ) : Fin (2^N) :=
    if ht : t∈A then Classical.choose (ht N) else 0
  have hf {t : ℝ} (ht : t∈A) : t∈orderedFKDyadicCell N (f t).val := by
    simp only [f,dite_eq_left ht]
    exact (Classical.choose_spec (ht N)).2
  have hin : Set.InjOn f A := by
    intro t ht s hs h
    have hcell : s∈orderedFKDyadicCell N (f t).val := h.symm ▸ hf hs
    exact orderedFKDecodedTime_same_stableCell_eq ht hs N (f t).val (f t).isLt
      (hf ht) hcell hN
  exact (Set.toFinite (f '' A)).of_finite_image hin

theorem orderedFKDecodedTimes_disjoint_of_different_tags {isDeath : Γ→Bool}
    {C : OrderedFKDyadicIndex Γ→Bool} {a b : Γ} (hab : a≠b)
    (hNo : ∀ᶠ n in atTop,C∉orderedFKDyadicPairEvent isDeath a b 0 n) :
    Disjoint (orderedFKDecodedTimes isDeath C a) (orderedFKDecodedTimes isDeath C b) := by
  refine Set.disjoint_left.mpr ?_
  intro t ht hs
  obtain ⟨n,hN⟩ := hNo.exists
  obtain ⟨i,hO,hcell⟩ := ht n
  have ho := orderedFKDecodedTime_cell_occupied hs n i.val hcell
  apply hN
  unfold orderedFKDyadicPairEvent
  refine Set.mem_iUnion.mpr ⟨i,?_⟩
  have hne : (a,i.val)≠(b,i.val) := fun h=>hab (congrArg Prod.fst h)
  simp only [Nat.add_zero,ite_eq_right hne]
  exact ⟨hO,ho⟩

theorem orderedFKDecodedTimes_not_dyadic {isDeath : Γ→Bool}
    {C : OrderedFKDyadicIndex Γ→Bool} {a : Γ} {t : ℝ}
    (ht : t∈orderedFKDecodedTimes isDeath C a)
    (hAvoid : ∀ n k,∀ᶠ m in atTop,C∉orderedFKDyadicEndpointEvent isDeath a n k m)
    (n k : ℕ) : t≠(k:ℝ)/(2:ℝ)^n := by
  intro he
  obtain ⟨m,hNo⟩ := (hAvoid n k).exists
  obtain ⟨i,hi,hC⟩ := ht (n+m)
  have H : (k:ℝ)/(2:ℝ)^n∈Set.Icc (orderedFKDyadicLo (n+m) i.val) (orderedFKDyadicHi (n+m) i.val) := by
    rw [←he]
    exact ⟨hC.1,hC.2.le⟩
  rcases orderedFKDyadicEndpoint_index n k m i.val H with h|h
  · exact hNo (Or.inl (h ▸ hi))
  · exact hNo (Or.inr (h ▸ hi))

theorem orderedFKDecodedTimes_finite_disjoint_ae [Countable Γ] (isDeath : Γ→Bool)
    (μ : Measure (OrderedFKDyadicIndex Γ→Bool)) (r : Γ→ℝ≥0)
    (H : OrderedFKDyadicFirstTwoMoments isDeath μ r) :
    ∀ᵐ C ∂μ,
      (∀ a,(orderedFKDecodedTimes isDeath C a).Finite) ∧
      (∀ a b,a≠b → Disjoint (orderedFKDecodedTimes isDeath C a) (orderedFKDecodedTimes isDeath C b)) := by
  filter_upwards [orderedFKDyadicEvents_ae_simultaneous isDeath μ r H] with C h
  exact ⟨fun a=>orderedFKDecodedTimes_finite (h.1 a a 1),
    fun a b hab=>orderedFKDecodedTimes_disjoint_of_different_tags hab (h.1 a b 0)⟩

theorem orderedFKDecodedTimes_no_dyadic_ae [Countable Γ] (isDeath : Γ→Bool)
    (μ : Measure (OrderedFKDyadicIndex Γ→Bool)) (r : Γ→ℝ≥0)
    (H : OrderedFKDyadicFirstTwoMoments isDeath μ r) :
    ∀ᵐ C ∂μ,∀ a t,t∈orderedFKDecodedTimes isDeath C a →
      ∀ n k : ℕ,t≠(k:ℝ)/(2:ℝ)^n := by
  filter_upwards [orderedFKDyadicEvents_ae_simultaneous isDeath μ r H] with C h
  intro a t ht n k
  exact orderedFKDecodedTimes_not_dyadic ht (h.2 a) n k


end TFIMCKG
