module
public import TFIMCKG.OrderedAnnulusUnicityProbability
public import TFIMCKG.OrderedBoundaryQuotient

/-! Fixed finite genuine induced anchor wiring. The terminal event
is intrinsic. Its law is obtained by a bounded deficit reweighting
of the free law, so no uniform-in-anchor-count mesh limit is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology BigOperators NNReal
set_option maxHeartbeats 900000

def orderedWireEqv {X : Type*} (R : X → X → Prop) : Setoid X where
  r := Relation.EqvGen R
  iseqv := ⟨Relation.EqvGen.refl,fun h => Relation.EqvGen.symm _ _ h,
    fun h g => Relation.EqvGen.trans _ _ _ h g⟩

def orderedWirePair {I G : Type*} (l r : G → I) (x y : I) : Prop :=
  ∃ e, l e=x ∧ r e=y

def orderedAnchorBefore {I : Type*} (C : I → I → Bool) : Setoid I :=
  orderedWireEqv (fun x y => C x y=true)

def orderedAnchorAfter {I G : Type*} (C : I → I → Bool) (l r : G → I) : Setoid I :=
  orderedWireEqv (fun x y => C x y=true ∨ orderedWirePair l r x y)

def orderedAnchorDefect {I G : Type*} (C : I → I → Bool) (l r : G → I) : ℕ :=
  Nat.card (Quotient (orderedAnchorBefore C)) - Nat.card (Quotient (orderedAnchorAfter C l r))

def orderedAnchorWeight {I G : Type*} (C : I → I → Bool) (l r : G → I) : ℝ :=
  (1/2:ℝ) ^ orderedAnchorDefect C l r

theorem orderedAnchorDefect_le {I G : Type*} [Fintype I] (C : I → I → Bool) (l r : G → I) :
    orderedAnchorDefect C l r ≤ Fintype.card I := by
  let Q := Quotient (orderedAnchorBefore C)
  let : Fintype Q := Fintype.ofFinite _
  have hCard : Nat.card Q≤Fintype.card I := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective (Quotient.mk (orderedAnchorBefore C)) Quotient.mk_surjective
  exact (Nat.sub_le _ _).trans hCard

theorem orderedAnchorWeight_bounds {I G : Type*} [Fintype I] (C : I → I → Bool) (l r : G → I) :
    (1/2:ℝ)^(Fintype.card I) ≤ orderedAnchorWeight C l r ∧ orderedAnchorWeight C l r≤1 := by
  let n := orderedAnchorDefect C l r
  have hn : n≤Fintype.card I := orderedAnchorDefect_le C l r
  change (1/2:ℝ)^(Fintype.card I) ≤ (1/2:ℝ)^n ∧ (1/2:ℝ)^n≤1
  constructor
  · rw [← Nat.sub_add_cancel hn,pow_add]
    exact mul_le_of_le_one_left (pow_nonneg (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num))
  · exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem orderedWire_freeAverage_lower {V E : Type*} [Fintype V] [Fintype E]
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0≤J e) (F : (E → Bool) → ℝ)
    (c : ℝ) (hF : ∀ a,c≤F a) :
    c≤fkFreeAverage s d J F := by
  have hz := fkFreePartition_pos s d J hJ
  unfold fkFreeAverage
  apply (le_div_iff₀ hz).mpr
  unfold fkFreePartition
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun a _ => by
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hF a) (fkFreeBondMarginal_nonneg s d J hJ a))

section Limit
variable {V E I G : Type*} [Fintype V] [Fintype E] [Nonempty V] [Fintype I]
variable [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)]

def orderedFiniteWireMeshWeight (s d : E → V) (Q : Finset ℝ)
    (A : I → CircleGraphQuery V Q) (l r : G → I) (M : ℕ) (a : GraphFKEdge V E M → Bool) : ℝ :=
  orderedAnchorWeight (fun i j => meshCircleQueries M s d Q a (A i) (A j)) l r

def orderedFiniteWireCircleWeight (s d : E → V) (Q : Finset ℝ)
    (A : I → CircleGraphQuery V Q) (l r : G → I) (w : PoissonIIDMarks ((E⊕V)×ℝ)) : ℝ :=
  orderedAnchorWeight (fun i j => markedCircleQueries s d Q w (A i) (A j)) l r

def orderedFiniteWireMeshRatio (s d : E → V) (Q : Finset ℝ)
    (A : I → CircleGraphQuery V Q) (l r : G → I) (J : E → ℝ) (g : ℝ) (M : ℕ)
    (F : (GraphFKEdge V E M → Bool) → ℝ) : ℝ :=
  fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun a => orderedFiniteWireMeshWeight s d Q A l r M a * F a) /
    fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (orderedFiniteWireMeshWeight s d Q A l r M)

def orderedFiniteWireCircleRatio (s d : E → V) (Q : Finset ℝ)
    (A : I → CircleGraphQuery V Q) (l r : G → I)
    (J : E → ℝ) (hJ : ∀ e, 0≤J e) (g : ℝ) (hg : 0≤g)
    (F : PoissonIIDMarks ((E⊕V)×ℝ) → ℝ) : ℝ :=
  commonPoissonFKMean (graphPoissonPhysicalLaw J hJ g hg) (circleGraphMarkedClusters s d ∅)
      (fun w => orderedFiniteWireCircleWeight s d Q A l r w * F w) /
    commonPoissonFKMean (graphPoissonPhysicalLaw J hJ g hg) (circleGraphMarkedClusters s d ∅)
      (orderedFiniteWireCircleWeight s d Q A l r)

private theorem orderedWire_stable_path_physical (s d : E → V)
    (J : E → ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (F : (M : ℕ) → (GraphFKEdge V E M → Bool) → ℝ)
    (Finf : PoissonIIDMarks ((E⊕V)×ℝ) → ℝ) (hF : ∀ M a, |F M a|≤1)
    (hS : ∀ᵐ w ∂graphPoissonPhysicalLaw J hJ g hg.le,
      ∀ᶠ M : ℕ in atTop, F M (graphPoissonSampleOpen w.2 M)=Finf w) :
    Tendsto (fun M => fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) (F M))
      atTop (𝓝 (commonPoissonFKMean (graphPoissonPhysicalLaw J hJ g hg.le)
        (circleGraphMarkedClusters s d ∅) Finf)) := by
  let rate := graphPoissonTotalIntensity (V:=V) J hJ g hg.le
  let p (c : E⊕V) := graphPoissonMarkIntensity J hJ g hg.le c / rate
  have hr : rate≠0 := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset (E⊕V)))
      (f := graphPoissonMarkIntensity J hJ g hg.le) (fun _ _ => zero_le)
      (Finset.mem_univ (.inr (Classical.choice ‹Nonempty V›)))
    exact ((show 0 < (⟨g,hg.le⟩ : ℝ≥0) from hg).trans_le h).ne'
  have hp : ∑ i,p i=1 := by
    simp only [p,div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hr
  have he (c : E⊕V) : rate*p c = graphPoissonMarkIntensity J hJ g hg.le c := by
    simp [p,mul_div_assoc',mul_comm,mul_div_cancel_right₀ _ hr]
  apply orderedFK_tendsto_stable_path s d J hJ g hg rate p hp
  · intro e
    rw [← NNReal.coe_mul,he]
    rfl
  · intro x
    rw [← NNReal.coe_mul,he]
    rfl
  · exact hF
  · exact hS

omit [Fintype I] [MeasurableSingletonClass (E ⊕ V)] in
theorem orderedFiniteWireWeight_common_sample (s d : E → V)
    (J : E → ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (Q : Finset ℝ) (hQ : ∀ q∈Q, q∈Set.Ico (0:ℝ) 1)
    (A : I → CircleGraphQuery V Q) (l r : G → I) :
    ∀ᵐ w ∂graphPoissonPhysicalLaw J hJ g hg.le, ∀ᶠ M : ℕ in atTop,
      orderedFiniteWireMeshWeight s d Q A l r M (graphPoissonSampleOpen w.2 M) =
        orderedFiniteWireCircleWeight s d Q A l r w := by
  let rate := graphPoissonTotalIntensity (V:=V) J hJ g hg.le
  let p (c : E⊕V) := graphPoissonMarkIntensity J hJ g hg.le c / rate
  have hr : rate≠0 := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset (E⊕V)))
      (f := graphPoissonMarkIntensity J hJ g hg.le) (fun _ _ => zero_le)
      (Finset.mem_univ (.inr (Classical.choice ‹Nonempty V›)))
    exact ((show 0 < (⟨g,hg.le⟩ : ℝ≥0) from hg).trans_le h).ne'
  have hp : ∑ i,p i=1 := by
    simp only [p,div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hr
  filter_upwards [graphPoissonSample_observations_eventually s d rate p hp Q hQ] with w hw
  filter_upwards [hw] with M hM
  unfold orderedFiniteWireMeshWeight orderedFiniteWireCircleWeight
  rw [hM.2]

/-- Transfer a bounded physical observable without requiring any
convergence of conditional expectations or of exploration decisions. -/
theorem orderedFiniteWireRatio_tendsto (s d : E → V)
    (J : E → ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (A : I → CircleGraphQuery V Q) (l r : G → I)
    (F : (M : ℕ) → (GraphFKEdge V E M → Bool) → ℝ)
    (Finf : PoissonIIDMarks ((E⊕V)×ℝ) → ℝ) (hf : ∀ M a, |F M a|≤1)
    (hs : ∀ᵐ w ∂graphPoissonPhysicalLaw J hJ g hg.le,
      ∀ᶠ M : ℕ in atTop, F M (graphPoissonSampleOpen w.2 M) = Finf w) :
    Tendsto (fun M => orderedFiniteWireMeshRatio s d Q A l r J g M (F M)) atTop
      (𝓝 (orderedFiniteWireCircleRatio s d Q A l r J hJ g hg.le Finf)) := by
  let W := orderedFiniteWireMeshWeight s d Q A l r
  let U := orderedFiniteWireCircleWeight s d Q A l r
  let c : ℝ := (1/2:ℝ)^(Fintype.card I)
  have hw₀ (M : ℕ) (a : GraphFKEdge V E M → Bool) : c≤W M a :=
    (orderedAnchorWeight_bounds _ l r).1
  have hc : 0<c := by unfold c; positivity
  have hw₁ (M : ℕ) (a : GraphFKEdge V E M → Bool) : |W M a|≤1 := by
    rw [abs_of_nonneg ((hw₀ M a).trans' hc.le)]
    exact (orderedAnchorWeight_bounds _ l r).2
  have hW := orderedFiniteWireWeight_common_sample s d J hJ g hg Q hQ A l r
  have hDen := orderedWire_stable_path_physical s d J hJ g hg W U hw₁ hW
  have hNum := orderedWire_stable_path_physical s d J hJ g hg (fun M a => W M a * F M a)
    (fun w => U w * Finf w)
    (by
      intro M a
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw₁ M a)).trans (hf M a))
    (by
      filter_upwards [hW,hs] with w hw hs'
      filter_upwards [hw,hs'] with M h₁ h₂
      exact congrArg₂ (· * ·) h₁ h₂)
  have hDenPos : c≤commonPoissonFKMean (graphPoissonPhysicalLaw J hJ g hg.le)
      (circleGraphMarkedClusters s d ∅) U :=
    ge_of_tendsto hDen (Eventually.of_forall fun M =>
      orderedWire_freeAverage_lower _ _ _ (graphFKCoupling_nonneg M J g hg hJ) _ c (hw₀ M))
  exact hNum.div hDen (hc.trans_le hDenPos).ne'

end Limit

section Mergers
variable {X I G : Type*}

def orderedWireFull (S : Setoid X) (A : I → X) (l r : G → I) : Setoid X :=
  orderedWireEqv (fun x y => S.r x y ∨ ∃ e, A (l e)=x ∧ A (r e)=y)

private theorem orderedWire_anchor_path {S : Setoid X} (A : I → X) (l r : G → I)
    {x y : X} (h : (orderedWireFull S A l r).r x y) :
    S.r x y ∨ ∃ i j, S.r x (A i) ∧
      (orderedAnchorAfter (fun i j => decide (S.r (A i) (A j))) l r).r i j ∧ S.r (A j) y := by
  change Relation.EqvGen (fun x y => S.r x y ∨ ∃ e, A (l e)=x ∧ A (r e)=y) x y at h
  induction h with
  | refl x => exact Or.inl (S.iseqv.refl x)
  | rel x y h =>
    rcases h with h|⟨g,h₁,h₂⟩
    · exact Or.inl h
    · refine Or.inr ⟨l g,r g,?_,Relation.EqvGen.rel _ _ (.inr ⟨g,rfl,rfl⟩),?_⟩
      · rw [h₁]
      · rw [h₂]
  | symm x y h ih =>
    rcases ih with ih|⟨i,j,hx,hij,hy⟩
    · exact Or.inl (S.iseqv.symm ih)
    · exact Or.inr ⟨j,i,S.iseqv.symm hy,Relation.EqvGen.symm _ _ hij,S.iseqv.symm hx⟩
  | trans x y z h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with h|⟨i,j,hx,hij,hy⟩ <;> rcases ih₂ with h'|⟨k,m,hy',hkm,hz⟩
    · exact Or.inl (S.iseqv.trans h h')
    · exact Or.inr ⟨k,m,S.iseqv.trans h hy',hkm,hz⟩
    · exact Or.inr ⟨i,j,hx,hij,S.iseqv.trans hy h'⟩
    · have hjk : (orderedAnchorAfter (fun i j => decide (S.r (A i) (A j))) l r).r j k :=
        Relation.EqvGen.rel _ _ (.inl (decide_eq_true (S.iseqv.trans hy hy')))
      exact Or.inr ⟨i,m,hx,Relation.EqvGen.trans _ _ _ hij (Relation.EqvGen.trans _ _ _ hjk hkm),hz⟩

private theorem orderedWire_before_iff (S : Setoid X) (A : I → X) (i j : I) :
    (orderedAnchorBefore (fun i j => decide (S.r (A i) (A j)))).r i j ↔ S.r (A i) (A j) := by
  constructor
  · intro h
    change Relation.EqvGen (fun i j => decide (S.r (A i) (A j))=true) i j at h
    induction h with
    | rel _ _ h => exact of_decide_eq_true h
    | refl => exact S.iseqv.refl _
    | symm _ _ _ h => exact S.iseqv.symm h
    | trans _ _ _ _ _ h h' => exact S.iseqv.trans h h'
  · exact fun h => Relation.EqvGen.rel _ _ (decide_eq_true h)

private theorem orderedWire_after_iff (S : Setoid X) (A : I → X) (l r : G → I) (i j : I) :
    (orderedAnchorAfter (fun i j => decide (S.r (A i) (A j))) l r).r i j ↔
      (orderedWireFull S A l r).r (A i) (A j) := by
  constructor
  · intro h
    change Relation.EqvGen (fun i j => decide (S.r (A i) (A j))=true ∨ orderedWirePair l r i j) i j at h
    induction h with
    | rel x y h =>
      rcases h with h|⟨e,he,he'⟩
      · exact Relation.EqvGen.rel _ _ (.inl (of_decide_eq_true h))
      · exact Relation.EqvGen.rel _ _ (.inr ⟨e,congrArg A he,congrArg A he'⟩)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ h => exact Relation.EqvGen.symm _ _ h
    | trans _ _ _ _ _ h h' => exact Relation.EqvGen.trans _ _ _ h h'
  · intro h
    rcases orderedWire_anchor_path A l r h with h|⟨u,v,hi,huv,hj⟩
    · exact Relation.EqvGen.rel _ _ (.inl (decide_eq_true h))
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (.inl (decide_eq_true hi)))
        (Relation.EqvGen.trans _ _ _ huv (Relation.EqvGen.rel _ _ (.inl (decide_eq_true hj))))

private theorem orderedWire_card_range {U W : Type*}
    (S : Setoid U) (f : U → W) (hf : ∀ i j, S.r i j ↔ f i=f j) :
    Nat.card (Quotient S) = Nat.card (Set.range f) := by
  let φ : Quotient S → Set.range f := Quotient.lift (fun i => ⟨f i,⟨i,rfl⟩⟩)
    (fun i j hij => Subtype.ext ((hf i j).mp hij))
  have hi : Function.Injective φ := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ i =>
      induction y using Quotient.inductionOn with
      | _ j =>
        intro h
        exact Quotient.sound ((hf i j).mpr (congrArg Subtype.val h))
  have hs : Function.Surjective φ := by
    rintro ⟨w,i,rfl⟩
    exact ⟨Quotient.mk _ i,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hi,hs⟩)

private theorem orderedWire_card_split {U : Type*} [Finite U] (P : U → Prop) :
    Nat.card U = Nat.card {x // P x} + Nat.card {x // ¬P x} := by
  let e : {x // P x} ⊕ {x // ¬P x} ≃ U := {
    toFun := Sum.elim Subtype.val Subtype.val
    invFun := fun x => if h : P x then .inl ⟨x,h⟩ else .inr ⟨x,h⟩
    left_inv := by rintro (⟨x,h⟩|⟨x,h⟩) <;> simp [h]
    right_inv := by intro x; by_cases h : P x <;> simp [h] }
  exact (Nat.card_congr e).symm.trans (Nat.card_sum)

/-- Wiring loses exactly the number of mergers seen from the
finite anchor set. Untouched intrinsic components are in bijection. -/
theorem orderedWire_full_count [Finite X] [Finite I] (S : Setoid X) (A : I → X) (l r : G → I) :
    Nat.card (Quotient S) = Nat.card (Quotient (orderedWireFull S A l r)) +
      orderedAnchorDefect (fun i j => decide (S.r (A i) (A j))) l r := by
  let T := orderedWireFull S A l r
  let U := Quotient S
  let W := Quotient T
  let f (i : I) : U := Quotient.mk S (A i)
  let g (i : I) : W := Quotient.mk T (A i)
  let q : U → W := Quotient.map id (fun x y h => Relation.EqvGen.rel _ _ (.inl h))
  have hq (x : X) : q (Quotient.mk S x) = Quotient.mk T x := rfl
  have hF (i : I) : q (f i)=g i := rfl
  have hMap (x : U) : x∉Set.range f → q x∉Set.range g := by
    induction x using Quotient.inductionOn with
    | _ x =>
      intro hx
      rintro ⟨i,hi⟩
      change Quotient.mk T (A i)=Quotient.mk T x at hi
      have h := orderedWire_anchor_path A l r (Quotient.exact hi.symm)
      rcases h with h|⟨u,v,hu,_,_⟩
      · exact hx ⟨i,Quotient.sound (S.iseqv.symm h)⟩
      · exact hx ⟨u,Quotient.sound (S.iseqv.symm hu)⟩
  let q' (x : {x : U // x∉Set.range f}) : {x : W // x∉Set.range g} := ⟨q x.val,hMap _ x.property⟩
  have hInj : Function.Injective q' := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ he
    apply Subtype.ext
    have hh := congrArg Subtype.val he
    change q x = q y at hh
    change x = y
    clear he hy
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        change Quotient.mk T x=Quotient.mk T y at hh
        rcases orderedWire_anchor_path A l r (Quotient.exact hh) with h|⟨u,v,hu,_,_⟩
        · exact Quotient.sound h
        · exact (hx ⟨u,Quotient.sound (S.iseqv.symm hu)⟩).elim
  have hSurj : Function.Surjective q' := by
    rintro ⟨w,hw⟩
    induction w using Quotient.inductionOn with
    | _ x =>
      have hX : Quotient.mk S x∉Set.range f := by
        rintro ⟨i,hi⟩
        exact hw ⟨i,(hF i).symm.trans (congrArg q hi)⟩
      exact ⟨⟨Quotient.mk S x,hX⟩,rfl⟩
  have hOff := Nat.card_congr (Equiv.ofBijective q' ⟨hInj,hSurj⟩)
  let C := fun i j => decide (S.r (A i) (A j))
  have hBefore : Nat.card (Quotient (orderedAnchorBefore C)) = Nat.card (Set.range f) :=
    orderedWire_card_range _ f (fun i j => ⟨
      fun h => Quotient.sound ((orderedWire_before_iff S A i j).mp h),
      fun h => (orderedWire_before_iff S A i j).mpr (Quotient.exact h)⟩)
  have hAfter : Nat.card (Quotient (orderedAnchorAfter C l r)) = Nat.card (Set.range g) :=
    orderedWire_card_range _ g (fun i j => ⟨
      fun h => Quotient.sound ((orderedWire_after_iff S A l r i j).mp h),
      fun h => (orderedWire_after_iff S A l r i j).mpr (Quotient.exact h)⟩)
  have hRep : Nat.card (Set.range g)≤Nat.card (Set.range f) := by
    let π : Set.range f → Set.range g := fun x => ⟨q x.val,by
      obtain ⟨i,hi⟩ := x.property
      exact ⟨i,(hF i).symm.trans (congrArg q hi)⟩⟩
    let : Fintype (Set.range f) := Fintype.ofFinite _
    let : Fintype (Set.range g) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    apply Fintype.card_le_of_surjective π
    rintro ⟨w,i,rfl⟩
    exact ⟨⟨f i,⟨i,rfl⟩⟩,Subtype.ext (hF i)⟩
  have hU := orderedWire_card_split (fun x : U => x∈Set.range f)
  have hW := orderedWire_card_split (fun x : W => x∈Set.range g)
  change Nat.card U = Nat.card W + orderedAnchorDefect C l r
  change Nat.card U = Nat.card W + (Nat.card (Quotient (orderedAnchorBefore C)) -
    Nat.card (Quotient (orderedAnchorAfter C l r)))
  rw [hBefore,hAfter]
  change Nat.card U = Nat.card W + (Nat.card {x : U // x∈Set.range f} -
    Nat.card {x : W // x∈Set.range g})
  change Nat.card {x : W // x∈Set.range g} ≤ Nat.card {x : U // x∈Set.range f} at hRep
  omega

end Mergers

section Slice
variable {X E I G : Type*} [Fintype X] [Fintype E] [Fintype I] [Fintype G]

def orderedWirePhysicalMatrix (s d : E → X) (a : E → Bool) (A : I → X) : I → I → Bool :=
  fun i j => decide (fkIntrinsicConnected s d a (A i) (A j))

omit [Fintype X] [Fintype E] [Fintype I] [Fintype G] in
theorem orderedWire_augmented_iff (s d : E → X) (a : E → Bool) (A : I → X) (l r : G → I)
    (x y : X) :
    fkIntrinsicConnected (Sum.elim s (A∘l)) (Sum.elim d (A∘r))
      (Sum.elim a (fun _ => true)) x y ↔
      (orderedWireFull (fkClusterSetoid s d a) A l r).r x y := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨b,hb,hx,hy⟩ := h
      rcases b with b|b
      · exact Relation.EqvGen.rel _ _ (.inl (Relation.EqvGen.rel _ _ ⟨b,hb,hx,hy⟩))
      · exact Relation.EqvGen.rel _ _ (.inr ⟨b,hx,hy⟩)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ h => exact Relation.EqvGen.symm _ _ h
    | trans _ _ _ _ _ h h' => exact Relation.EqvGen.trans _ _ _ h h'
  · intro h
    have hPhys {u v : X} (h : fkIntrinsicConnected s d a u v) :
        fkIntrinsicConnected (Sum.elim s (A∘l)) (Sum.elim d (A∘r))
          (Sum.elim a (fun _ => true)) u v := by
      induction h with
      | rel x y h =>
        obtain ⟨e,he,hx,hy⟩ := h
        exact Relation.EqvGen.rel _ _ ⟨.inl e,he,hx,hy⟩
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ h => exact Relation.EqvGen.symm _ _ h
      | trans _ _ _ _ _ h h' => exact Relation.EqvGen.trans _ _ _ h h'
    change Relation.EqvGen (fun x y => fkIntrinsicConnected s d a x y ∨ ∃ e, A (l e)=x ∧ A (r e)=y) x y at h
    induction h with
    | rel x y h =>
      rcases h with h|⟨e,hx,hy⟩
      · exact hPhys h
      · exact Relation.EqvGen.rel _ _ ⟨.inr e,rfl,hx,hy⟩
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ h => exact Relation.EqvGen.symm _ _ h
    | trans _ _ _ _ _ h h' => exact Relation.EqvGen.trans _ _ _ h h'

omit [Fintype E] [Fintype G] in
theorem orderedWire_augmented_count (s d : E → X) (a : E → Bool) (A : I → X) (l r : G → I) :
    Nat.card (Quotient (fkClusterSetoid s d a)) =
      Nat.card (Quotient (fkClusterSetoid (Sum.elim s (A∘l)) (Sum.elim d (A∘r))
        (Sum.elim a (fun _ => true)))) + orderedAnchorDefect (orderedWirePhysicalMatrix s d a A) l r := by
  have h : fkClusterSetoid (Sum.elim s (A∘l)) (Sum.elim d (A∘r))
      (Sum.elim a (fun _ => true)) = orderedWireFull (fkClusterSetoid s d a) A l r := by
    ext x y
    exact orderedWire_augmented_iff s d a A l r x y
  rw [h]
  exact orderedWire_full_count (fkClusterSetoid s d a) A l r

/-- Conditional joint weights multiply by the actual merger factor;
the extra fixed-open bits contribute just their constant bond product. -/
theorem orderedWire_sliceWeight_factor (s d : E → X) (J : E → ℝ) (K : G → ℝ)
    (A : I → X) (l r : G → I) (a : E → Bool) :
    fkBoundarySliceWeight (Sum.elim s (A∘l)) (Sum.elim d (A∘r)) (Sum.elim J K) (a,fun _ => true) =
      fkBondWeight K (fun _ => true) *
        (fkFreeBondMarginal s d J a * orderedAnchorWeight (orderedWirePhysicalMatrix s d a A) l r) := by
  have hProd : fkBondWeight (Sum.elim J K) (Sum.elim a (fun _ : G => true)) =
      fkBondWeight J a * fkBondWeight K (fun _ => true) := by
    unfold fkBondWeight
    rw [Fintype.prod_sum_type]
    rfl
  let old := Nat.card (Quotient (fkClusterSetoid s d a))
  let wired := Nat.card (Quotient (fkClusterSetoid (Sum.elim s (A∘l)) (Sum.elim d (A∘r))
    (Sum.elim a (fun _ => true))))
  let n := orderedAnchorDefect (orderedWirePhysicalMatrix s d a A) l r
  have hCount : old=wired+n := orderedWire_augmented_count s d a A l r
  have hPow : (2:ℝ)^old*(1/2:ℝ)^n=(2:ℝ)^wired := by
    rw [hCount,pow_add,mul_assoc,← mul_pow]
    norm_num
  simp only [fkBoundarySliceWeight,fkFreeBondMarginal,fkFreeBondWeight_eq_two_pow_clusters,
    ← Nat.card_eq_fintype_card,hProd,orderedAnchorWeight]
  change (2:ℝ)^wired*(fkBondWeight J a*fkBondWeight K (fun _ => true)) =
    fkBondWeight K (fun _ => true)*((2:ℝ)^old*fkBondWeight J a*(1/2:ℝ)^n)
  calc
    _ = fkBondWeight K (fun _ => true) * (fkBondWeight J a*(2:ℝ)^wired) := by ring
    _ = _ := by rw [← hPow]; ring

theorem orderedWire_sliceMean_ratio (s d : E → X) (J : E → ℝ) (K : G → ℝ)
    (hJ : ∀ e,0≤J e) (hK : ∀ e,0<K e)
    (A : I → X) (l r : G → I) (F : (E → Bool) → ℝ) :
    finiteSliceMean (fkBoundarySliceWeight (Sum.elim s (A∘l)) (Sum.elim d (A∘r)) (Sum.elim J K))
      (fun a => F a.1) (fun _ => true) =
      fkFreeAverage s d J (fun a => orderedAnchorWeight (orderedWirePhysicalMatrix s d a A) l r * F a) /
      fkFreeAverage s d J (fun a => orderedAnchorWeight (orderedWirePhysicalMatrix s d a A) l r) := by
  let c := fkBondWeight K (fun _ => true)
  have hc : 0<c := by
    unfold c fkBondWeight
    apply Finset.prod_pos
    intro e _
    change 0 < 1 - Real.exp (-2*K e)
    rw [sub_pos,Real.exp_lt_one_iff]
    linarith only [hK e]
  let B := fkFreeBondMarginal s d J
  let W a := orderedAnchorWeight (orderedWirePhysicalMatrix s d a A) l r
  let z := fkFreePartition s d J
  have hz : 0<z := fkFreePartition_pos s d J hJ
  unfold finiteSliceMean finiteSlicePartition fkFreeAverage
  simp_rw [orderedWire_sliceWeight_factor s d J K A l r]
  have hN : (∑ a, c*(B a*W a)*F a) = c*(∑ a, B a*(W a*F a)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hD : (∑ a, c*(B a*W a)) = c*(∑ a, B a*W a) := by rw [Finset.mul_sum]
  rw [hN,hD,mul_div_mul_left _ _ hc.ne',div_div_div_cancel_right₀ hz.ne']

end Slice

section LocalUniqueness
variable {V E I G : Type*} [Fintype V] [Fintype E] [Nonempty V] [Fintype I] [Fintype G]
variable [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)]

def orderedWireSnap (M : ℕ) {Q : Finset ℝ} (A : I → CircleGraphQuery V Q) (i : I) :
    GraphFKVertex V M :=
  ((A i).1,halfOpenCircleCell M (A i).2.1)

def orderedFiniteWireTwoArmSlice (s d : E → V) (Q : Finset ℝ) (A : I → CircleGraphQuery V Q)
    (l r : G → I) (J : E → ℝ) (K : G → ℝ) (g : ℝ)
    (H : E → Bool) (U T : V → Prop) (M : ℕ) : ℝ :=
  finiteSliceMean
    (fkBoundarySliceWeight
      (Sum.elim (graphFKSrc s) (orderedWireSnap M A ∘ l))
      (Sum.elim (graphFKDst d) (orderedWireSnap M A ∘ r))
      (Sum.elim (graphFKCoupling M J g) K))
    (fun a => if orderedMeshTwoArmFailure s d H U T a.1 then 1 else 0)
    (fun _ => true)

/-- The exact fixed-open slice for finite induced anchor wiring,
and the continuum limit with intrinsic geometric observables. -/
theorem orderedFiniteWireTwoArmSlice_tendsto (s d : E → V)
    (J : E → ℝ) (hJ : ∀ e,0≤J e) (K : G → ℝ) (hK : ∀ e,0<K e) (g : ℝ) (hg : 0<g)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (A : I → CircleGraphQuery V Q) (l r : G → I) (H : E → Bool) (U T : V → Prop) :
    Tendsto (orderedFiniteWireTwoArmSlice s d Q A l r J K g H U T) atTop
      (𝓝 (orderedFiniteWireCircleRatio s d Q A l r J hJ g hg.le
        (fun w => if orderedCircleTwoArmFailure s d H U T w then 1 else 0))) := by
  let F (M : ℕ) (a : GraphFKEdge V E M → Bool) : ℝ :=
    if orderedMeshTwoArmFailure s d H U T a then 1 else 0
  let Finf (w : PoissonIIDMarks ((E⊕V)×ℝ)) : ℝ :=
    if orderedCircleTwoArmFailure s d H U T w then 1 else 0
  have hF (M a) : |F M a|≤1 := by unfold F; split <;> norm_num
  let rate := graphPoissonTotalIntensity (V:=V) J hJ g hg.le
  let p (c : E⊕V) := graphPoissonMarkIntensity J hJ g hg.le c / rate
  have hr : rate≠0 := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset (E⊕V)))
      (f := graphPoissonMarkIntensity J hJ g hg.le) (fun _ _ => zero_le)
      (Finset.mem_univ (.inr (Classical.choice ‹Nonempty V›)))
    exact ((show 0 < (⟨g,hg.le⟩ : ℝ≥0) from hg).trans_le h).ne'
  have hp : ∑ i,p i=1 := by
    simp only [p,div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hr
  have hStable : ∀ᵐ w ∂graphPoissonPhysicalLaw J hJ g hg.le,
      ∀ᶠ M : ℕ in atTop, F M (graphPoissonSampleOpen w.2 M)=Finf w := by
    filter_upwards [orderedAnnulusCommonSample_twoArm s d H U T rate p hp] with w hw
    filter_upwards [hw] with M he
    by_cases h : orderedCircleTwoArmFailure s d H U T w
    · simp [F,Finf,h,he.mpr h]
    · have h' : ¬orderedMeshTwoArmFailure s d H U T (graphPoissonSampleOpen w.2 M) :=
        fun hm => h (he.mp hm)
      simp [F,Finf,h,h']
  have hLim := orderedFiniteWireRatio_tendsto s d J hJ g hg Q hQ A l r F Finf hF hStable
  apply hLim.congr
  intro M
  symm
  have hMatrix (a : GraphFKEdge V E M → Bool) :
      orderedWirePhysicalMatrix (graphFKSrc s) (graphFKDst d) a (orderedWireSnap M A) =
        (fun i j => meshCircleQueries M s d Q a (A i) (A j)) := by
    funext i j
    unfold orderedWirePhysicalMatrix meshCircleQueries orderedWireSnap
    exact decide_eq_decide.mpr Iff.rfl
  unfold orderedFiniteWireTwoArmSlice orderedFiniteWireMeshRatio orderedFiniteWireMeshWeight
  have hRatio := orderedWire_sliceMean_ratio (graphFKSrc s) (graphFKDst d)
    (graphFKCoupling M J g) K (graphFKCoupling_nonneg M J g hg hJ) hK (orderedWireSnap M A) l r (F M)
  simp only [hMatrix] at hRatio
  convert hRatio using 2

theorem orderedFiniteWireTwoArm_limit_upper (s d : E → V)
    (J : E → ℝ) (hJ : ∀ e,0≤J e) (K : G → ℝ) (hK : ∀ e,0<K e) (g : ℝ) (hg : 0<g)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (A : I → CircleGraphQuery V Q) (l r : G → I) (H : E → Bool) (U T : V → Prop) (ε : ℝ)
    (hBound : ∀ᶠ M : ℕ in atTop, orderedFiniteWireTwoArmSlice s d Q A l r J K g H U T M≤ε) :
    orderedFiniteWireCircleRatio s d Q A l r J hJ g hg.le
      (fun w => if orderedCircleTwoArmFailure s d H U T w then 1 else 0) ≤ ε :=
  le_of_tendsto (orderedFiniteWireTwoArmSlice_tendsto s d J hJ K hK g hg Q hQ A l r H U T) hBound

end LocalUniqueness
end TFIMCKG
