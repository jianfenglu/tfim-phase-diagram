module

public import TFIMCKG.OrderedRectangle

/-! A central-strip failure event after cutting the lateral pin bonds, with
the exact quantum pressure bound. In particular there are no winding or
exterior-pin shortcuts in the event used here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology BigOperators Classical

private theorem pinnedBondWeight_zero_of_zero_open {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (lo hi : Finset V) (J : E → ℝ) (ω : E → Bool) (e : E)
    (hJ : J e = 0) (he : ω e = true) : fkPinnedBondWeight src dst lo hi J true ω = 0 := by
  classical
  unfold fkPinnedBondWeight fkJointWeight
  have hz : fkBondWeight J ω = 0 := by
    unfold fkBondWeight
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [he,hJ]
  apply Finset.sum_eq_zero
  intro s _
  split_ifs <;> simp [hz]

private theorem pinnedBondWeight_nonneg_rect {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (lo hi : Finset V) (J : E → ℝ) (ω : E → Bool)
    (hJ : ∀ e, 0 ≤ J e) : 0 ≤ fkPinnedBondWeight src dst lo hi J true ω := by
  unfold fkPinnedBondWeight fkJointWeight
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> first | exact fkBondWeight_nonneg J hJ ω | rfl)

private theorem pinnedEvent_on_support {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (lo hi : Finset V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {P Q : (E → Bool) → Prop}
    (h : ∀ ω, fkPinnedBondWeight src dst lo hi J true ω ≠ 0 → P ω → Q ω) :
    fkPinnedEventProbability src dst lo hi J P ≤ fkPinnedEventProbability src dst lo hi J Q := by
  unfold fkPinnedEventProbability
  apply div_le_div_of_nonneg_right _
    (Finset.sum_nonneg fun ω _ => pinnedBondWeight_nonneg_rect src dst lo hi J ω hJ)
  apply Finset.sum_le_sum
  intro ω _
  by_cases hw : fkPinnedBondWeight src dst lo hi J true ω = 0
  · simp [hw]
  · by_cases hP : P ω
    · simp [hP,h ω hw hP]
    · by_cases hQ : Q ω
      · simpa only [ite_eq_right hP,ite_eq_left hQ] using pinnedBondWeight_nonneg_rect src dst lo hi J ω hJ
      · simp [hP,hQ]

def rectNoSideLinks {n h M : ℕ} (ω : GraphFKEdge (RectPinVertex n h) (RectPinEdge n h) M → Bool)
    : GraphFKEdge (RectPinVertex n h) (RectPinEdge n h) M → Bool
  | .inl (.inr _,_) => false
  | e => ω e

/-- A crossing from row p to row q uses only intrinsic nearest-neighbor
edges within this strip. Lateral links are disabled by definition. -/
def rectIntrinsicCross {n h M : ℕ} (p q : ℕ)
    (ω : GraphFKEdge (RectPinVertex n h) (RectPinEdge n h) M → Bool) : Prop :=
  ∃ x y : (Fin (n+1) × Fin (h+2)) × Fin (M+1),
    x.1.2.val = p ∧ y.1.2.val = q ∧
      fkIntrinsicConnected (graphFKSrc rectPinSrc) (graphFKDst rectPinDst)
        (fkRestrictToStrip (graphFKSrc rectPinSrc) (graphFKDst rectPinDst)
          (fun z => rectPinHeight z.1) p q (rectNoSideLinks ω))
        (Sum.inl x.1,x.2) (Sum.inl y.1,y.2)

def rectCutNoCrossProbability (n h M p q : ℕ) (k g : ℝ) : ℝ :=
  fkPinnedEventProbability (graphFKSrc rectPinSrc) (graphFKDst rectPinDst) (graphPinColumns M (rectPinBottom n h))
    (graphPinColumns M (rectPinPositive n h)) (graphFKCoupling M (rectCutCouplings n h k) g)
    (fun ω => ¬rectIntrinsicCross p q ω)

private theorem rectHeightStep {n h M : ℕ}
    (e : GraphFKEdge (RectPinVertex n h) (RectPinEdge n h) M) :
    let src := graphFKSrc (M := M) (rectPinSrc (n := n) (h := h))
    let dst := graphFKDst (M := M) (rectPinDst (n := n) (h := h))
    rectPinHeight (src e).1 ≤ rectPinHeight (dst e).1 + 1 ∧
      rectPinHeight (dst e).1 ≤ rectPinHeight (src e).1 + 1 := by
  dsimp only
  rcases e with ⟨e,t⟩|⟨z,t⟩
  · rcases e with (⟨x,i⟩|⟨x,i⟩)|⟨r,i⟩
    all_goals (simp [graphFKSrc,graphFKDst,rectPinSrc,rectPinDst,rectPinHeight,rectInteriorRow]; try omega)
  · simp [graphFKSrc,graphFKDst]

private theorem rectBottom_is_core {n h : ℕ} {x : RectPinVertex n h}
    (hx : x ∈ rectPinBottom n h) : ∃ c : Fin (n+1), x = .inl (c,0) := by
  rcases x with ⟨c,y⟩|p
  · exact ⟨c,by simp [rectPinBottom] at hx; simp [hx]⟩
  · simp [rectPinBottom] at hx

private theorem rectPositive_is_top_or_side {n h : ℕ} {y : RectPinVertex n h}
    (hy : y ∈ rectPinPositive n h) :
    (∃ c : Fin (n+1), y = .inl (c,Fin.last (h+1))) ∨ (∃ p : Bool × Fin h, y = .inr p) := by
  rcases y with ⟨c,y⟩|p
  · left
    exact ⟨c,by simp [rectPinPositive,rectPinSides,rectPinTop] at hy; simp [hy]⟩
  · exact Or.inr ⟨p,rfl⟩

/-- Under the actual side-cut law, a bottom-to-plus open component cannot
escape through the isolated side pins. Its top-to-bottom path therefore
contains a true crossing wholly inside every intermediate strip. -/
theorem rectCutNoCrossProbability_le_noPinConnection (n h M p q : ℕ) (k g : ℝ)
    (hk : 0 ≤ k) (hg : 0 < g) (hpq : p < q) (hq : q ≤ h+1) :
    rectCutNoCrossProbability n h M p q k g ≤
      fkNoPinConnectionProbability (graphFKSrc rectPinSrc) (graphFKDst rectPinDst)
        (graphPinColumns M (rectPinBottom n h)) (graphPinColumns M (rectPinPositive n h))
        (graphFKCoupling M (rectCutCouplings n h k) g) := by
  let src := graphFKSrc (M := M) (rectPinSrc (n := n) (h := h))
  let dst := graphFKDst (M := M) (rectPinDst (n := n) (h := h))
  let J := graphFKCoupling (V := RectPinVertex n h) M (rectCutCouplings n h k) g
  let lo := graphPinColumns M (rectPinBottom n h)
  let hi := graphPinColumns M (rectPinPositive n h)
  change _ ≤ fkPinnedEventProbability src dst lo hi J (fkNoPinConnection src dst lo hi)
  apply pinnedEvent_on_support src dst lo hi J (graphFKCoupling_nonneg M _ g hg (rectCutCouplings_nonneg n h hk))
  intro ω wω hω
  have hclosed (r : Bool × Fin h) (t : Fin (M+1)) : ω (.inl (.inr r,t)) = false := by
    by_contra hc
    have ht : ω (.inl (.inr r,t)) = true := Bool.eq_true_of_ne_false hc
    exact wω (pinnedBondWeight_zero_of_zero_open src dst lo hi J ω (.inl (.inr r,t))
      (by simp [J,graphFKCoupling,rectCutCouplings]) ht)
  have hmask : rectNoSideLinks ω = ω := by
    funext e
    rcases e with ((⟨u|r,t⟩)|z)
    · rfl
    · exact (hclosed r t).symm
    · rfl
  let isCore : GraphFKVertex (RectPinVertex n h) M → Bool :=
    fun z => match z.1 with | .inl _ => true | .inr _ => false
  have hcore : fkColorCompatible src dst ω isCore := by
    intro e he
    rcases e with ((⟨u|r,t⟩)|z)
    · rcases u with u|u <;> rfl
    · rw [hclosed] at he
      contradiction
    · rfl
  rintro ⟨x,t⟩ hxt ⟨y,u⟩ hyu hconn
  have hx : x ∈ rectPinBottom n h := (Finset.mem_product.mp hxt).1
  have hy : y ∈ rectPinPositive n h := (Finset.mem_product.mp hyu).1
  obtain ⟨c,rfl⟩ := rectBottom_is_core hx
  rcases rectPositive_is_top_or_side hy with ⟨d,rfl⟩|⟨r,rfl⟩
  · apply hω
    unfold rectIntrinsicCross
    rw [hmask]
    have hc := fkIntrinsicStripCross_of_connection src dst (fun z => rectPinHeight z.1) hpq.le ω
      (fun e _ => rectHeightStep e) (by simp [rectPinHeight]) (by simpa [rectPinHeight] using hq) hconn
    obtain ⟨⟨l,t'⟩,⟨r,u'⟩,hl,hr,hpath⟩ := hc
    let sideLabel : GraphFKVertex (RectPinVertex n h) M → Option (Bool × Fin h) :=
      fun z => match z.1 with | .inl _ => none | .inr b => some b
    have hstay {z z' : GraphFKVertex (RectPinVertex n h) M}
        (hz : fkIntrinsicConnected src dst
          (fkRestrictToStrip src dst (fun w => rectPinHeight w.1) p q ω) z z') :
        sideLabel z = sideLabel z' := by
      induction hz with
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | rel a b hab =>
        obtain ⟨e,he,rfl,rfl⟩ := hab
        have he' : ω e = true := by
          cases hh : ω e
          · simp [fkRestrictToStrip, hh] at he
          · rfl
        rcases e with ⟨e,t⟩|⟨z,t⟩
        · rcases e with (l|r)|s
          · rfl
          · rfl
          · rw [hclosed] at he'
            contradiction
        · rfl
    have hh := hstay hpath
    rcases l with l|l <;> rcases r with r|r
    · exact ⟨(l,t'),(r,u'),hl,hr,hpath⟩
    · change none = some r at hh
      contradiction
    · change some l = none at hh
      contradiction
    · change some l = some r at hh
      injection hh with hh'
      subst r
      have he : p = q := hl.symm.trans hr
      omega
  · have h := fkIntrinsicConnected_color_eq hcore hconn
    change true = false at h
    contradiction

/-- The physical strip failure probability on all sufficiently fine
meshes inherits the exact positive-field pressure estimate (with an
arbitrarily small slack). This is an intrinsic crossing after lateral
removal; upper/lower row fields are still present. -/
theorem eventually_rectCutNoCross_le_exp (n h p q : ℕ) (g : ℝ) (hg : 0 < g)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hpq : p < q) (hq : q ≤ h+1)
    (m : ℝ) (hm : 0 < m)
    (hmag : ∀ k ∈ Set.Icc a b, ∀ x (i : ℕ), i ≤ h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, rectCutNoCrossProbability n h M p q b g ≤
      Real.exp (4*|b| * h - 2*((n:ℝ)+1)*m^2*(b-a)) + ε := by
  have hcut := rectCutPinnedRatio_le_exp n h g hg ha hab m hm hmag
  have hlim := graphFKNoPinConnection_tendsto (rectPinSrc (n := n) (h := h)) rectPinDst
    (rectCutCouplings n h b) g hg (rectPinBottom n h) (rectPinPositive n h) (rectPin_disjoint n h)
  have hbound : rectCutPinnedPartition n h b g false / rectCutPinnedPartition n h b g true <
      Real.exp (4*|b| * h - 2*((n:ℝ)+1)*m^2*(b-a)) + ε := by linarith
  filter_upwards [hlim.eventually_lt_const hbound] with M hM
  exact (rectCutNoCrossProbability_le_noPinConnection n h M p q b g (ha.trans hab) hg hpq hq).trans hM.le

end TFIMCKG
