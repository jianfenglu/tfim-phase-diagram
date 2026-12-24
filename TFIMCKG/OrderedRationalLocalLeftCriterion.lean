module
public import TFIMCKG.OrderedLimitRationalVariation
public import TFIMCKG.OrderedLimitRationalLeftSequence
public import Mathlib.Algebra.BigOperators.Fin

/-! Bounded rational variation forces an eventually constant all-rational
left neighborhood at every positive real cut. The neighborhood's value
need not be the measured value at a rational endpoint. The independent
short-interval estimate is what supplies that second property. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical NNReal NNRat Topology BigOperators

private def orderedRationalFlipAppend (F : OrderedRationalFlipFamily)
    (p q : OrderedWorldlineRationalTime) (hpq : p.val≤q.val)
    (hAfter : ∀ j,(F.right j).val≤p.val) : OrderedRationalFlipFamily := by
  let a : Fin (F.n+1)→OrderedWorldlineRationalTime := Fin.snoc F.left p
  let b : Fin (F.n+1)→OrderedWorldlineRationalTime := Fin.snoc F.right q
  have hd (i : Fin F.n) : Disjoint (Ico ((F.left i).val:ℝ) ((F.right i).val:ℝ))
      (Ico (p.val:ℝ) (q.val:ℝ)) := by
    apply Set.disjoint_left.mpr
    intro y hy hy'
    have h := (show ((F.right i).val:ℝ)≤(p.val:ℝ) by exact_mod_cast (hAfter i)).trans hy'.1
    exact (not_lt_of_ge h) hy.2
  refine ⟨F.n+1,a,b,?_,?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [a,b] using hpq
    | cast i => simpa [a,b] using F.ordered i
  · intro i j hne
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact False.elim (hne rfl)
      | cast j => simpa [a,b] using (hd j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa [a,b] using hd i
      | cast j =>
        have hij : i≠j := fun h=>hne (congrArg Fin.castSucc h)
        simpa [a,b] using F.separated hij

private theorem orderedRationalFlipAppend_count (F : OrderedRationalFlipFamily)
    (p q : OrderedWorldlineRationalTime) (hpq : p.val≤q.val)
    (hAfter : ∀ j,(F.right j).val≤p.val) (w : OrderedSingleRationalRod) (h : w p≠w q) :
    orderedRationalFlipCount (orderedRationalFlipAppend F p q hpq hAfter) w =
      orderedRationalFlipCount F w+1 := by
  change (Finset.univ.filter (fun i : Fin (F.n+1)=>
    w (Fin.snoc (α := fun _=>OrderedWorldlineRationalTime) F.left p i)≠w (Fin.snoc (α := fun _=>OrderedWorldlineRationalTime) F.right q i))).card=
    (Finset.univ.filter (fun i : Fin F.n=>w (F.left i)≠w (F.right i))).card+1
  rw [Finset.card_filter,Finset.card_filter,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,ite_eq_left h]

/-- A deterministic all-rational left limit for each positive real cut,
including t=1 as a cut even though 1 is not a cylinder coordinate. -/
theorem orderedRationalVariation_leftLocallyConstant (w : OrderedSingleRationalRod)
    (hw : orderedRationalVariationBounded w) (t : ℝ) (ht : 0<t) :
    ∃ a : ℝ, 0≤a ∧ a<t ∧ ∀ p q : OrderedWorldlineRationalTime,
      a<(p.val:ℝ) → (p.val:ℝ)<t → a<(q.val:ℝ) → (q.val:ℝ)<t → w p=w q := by
  obtain ⟨M,hM⟩ := hw
  let B : Set ℕ := {b | ∃ F : OrderedRationalFlipFamily,
    (∀ i,((F.right i).val:ℝ)<t) ∧ orderedRationalFlipCount F w=b}
  have hB : BddAbove B := by
    refine ⟨M,?_⟩
    rintro b ⟨F,hF,rfl⟩
    exact hM F
  have hBn : B.Nonempty := by
    let F : OrderedRationalFlipFamily :=
      ⟨0,Fin.elim0,Fin.elim0,(by intro i; exact Fin.elim0 i),(by intro i j _; exact Fin.elim0 i)⟩
    exact ⟨orderedRationalFlipCount F w,F,fun i=>Fin.elim0 i,rfl⟩
  obtain ⟨F,hF,hMax⟩ := Nat.sSup_mem hBn hB
  let S := insert (0:ℝ) (Finset.univ.image (fun i=>((F.right i).val:ℝ)))
  have hSn : S.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let a := S.max' hSn
  have ha₀ : 0≤a := Finset.le_max' S 0 (Finset.mem_insert_self _ _)
  have ha : a<t := (Finset.max'_lt_iff S hSn).mpr (by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact ht
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
      exact hF j)
  have hright (j : Fin F.n) : ((F.right j).val:ℝ)≤a := Finset.le_max' S _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  refine ⟨a,ha₀,ha,?_⟩
  have hOrd (p q : OrderedWorldlineRationalTime) (hpq : p.val≤q.val)
      (hp : a<(p.val:ℝ)) (hq : (q.val:ℝ)<t) : w p=w q := by
    by_contra h
    have hAfter (j : Fin F.n) : (F.right j).val≤p.val := by
      have hh := (hright j).trans hp.le
      exact_mod_cast hh
    let G := orderedRationalFlipAppend F p q hpq hAfter
    have hG (i : Fin G.n) : ((G.right i).val:ℝ)<t := by
      induction i using Fin.lastCases with
      | last => simpa [G,orderedRationalFlipAppend] using hq
      | cast i => simpa [G,orderedRationalFlipAppend] using hF i
    have hIn : orderedRationalFlipCount G w∈B := ⟨G,hG,rfl⟩
    have hLe := le_csSup hB hIn
    rw [orderedRationalFlipAppend_count F p q hpq hAfter w h,hMax] at hLe
    omega
  intro p q hp hpt hq hqt
  rcases le_total p.val q.val with hpq|hqp
  · exact hOrd p q hpq hp hqt
  · exact (hOrd q p hqp hq hpt).symm

/-- The probabilistic endpoint bit equals the eventual all-rational
left value. This does not treat the circular seam at zero. -/
theorem orderedLimit_rationalLocalLeft_correct_ae (z : ℤ×ℤ) (wall : OrderedBoxWall)
    (pad : Bool) (g : ℝ≥0) (K : ℝ)
    (b : OrderedWorldlineRationalTime) (hb : 0<(b.val:ℝ))
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    ∀ᵐ X ∂μ, ∃ a : ℝ,0≤a ∧ a<(b.val:ℝ) ∧ ∀ q : OrderedWorldlineRationalTime,
      a<(q.val:ℝ) → (q.val:ℝ)<(b.val:ℝ) → X (z,q)=X (z,b) := by
  obtain ⟨q,hq,hEq⟩ := orderedLimit_exists_geometricLeftSequence z wall pad g K b hb μ hConv
  filter_upwards [orderedLimit_rationalVariation_ae z wall pad g K μ hConv,hEq] with X hVar hX
  obtain ⟨a,ha₀,ha,hLeft⟩ := orderedRationalVariation_leftLocallyConstant
    (orderedGlobalRationalRod z X) hVar (b.val:ℝ) hb
  have hPow : Tendsto (fun n : ℕ=>(1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hNear : ∀ᶠ n in atTop,(1/2:ℝ)^n < (b.val:ℝ)-a := hPow.eventually_lt_const (sub_pos.mpr ha)
  obtain ⟨n,hn,he⟩ := (hNear.and hX).exists
  have hna : a<((q n).val:ℝ) := by linarith [(hq n).2]
  have hnb : ((q n).val:ℝ)<(b.val:ℝ) := sub_pos.mp (hq n).1
  refine ⟨a,ha₀,ha,?_⟩
  exact fun p hp hpb=>(hLeft p (q n) hp hpb hna hnb).trans he

end TFIMCKG
