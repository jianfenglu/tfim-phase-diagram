module
public import TFIMCKG.OrderedAmbientMultitimeDefect
public import Mathlib.Data.Finset.Lattice.Fold

/-! Finite rational tests of the physical variation. Each changed pair
pays one distinct actual mark, using [left,right) because the original
physical parity counts marks strictly before the observation time. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical NNReal NNRat ENNReal BigOperators Topology

structure OrderedRationalFlipFamily where
  n : ℕ
  left : Fin n→OrderedWorldlineRationalTime
  right : Fin n→OrderedWorldlineRationalTime
  ordered : ∀ i,(left i).val≤(right i).val
  separated : Pairwise fun i j => Disjoint
    (Ico ((left i).val:ℝ) ((right i).val:ℝ))
    (Ico ((left j).val:ℝ) ((right j).val:ℝ))

def orderedRationalFlipCount (F : OrderedRationalFlipFamily) (w : OrderedSingleRationalRod) : ℕ :=
  (Finset.univ.filter (fun i=>w (F.left i)≠w (F.right i))).card

theorem orderedRationalFlipCount_le_size (F : OrderedRationalFlipFamily)
    (w : OrderedSingleRationalRod) : orderedRationalFlipCount F w≤F.n := by
  unfold orderedRationalFlipCount
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem orderedRationalFlipCount_le_actual_cuts (F : OrderedRationalFlipFamily)
    (S : Finset ℝ) (p : ℝ→Bool) (hS : orderedWorldlineHasFiniteCuts S p) :
    orderedRationalFlipCount F (fun q=>p (q.val:ℝ))≤S.card := by
  let a (i : Fin F.n) := ((F.left i).val:ℝ)
  let b (i : Fin F.n) := ((F.right i).val:ℝ)
  let M : Finset (Fin F.n) := Finset.univ.filter (fun i=>p (a i)≠p (b i))
  have hCut (i : Fin F.n) (hi : i∈M) : ∃ t∈S,t∈Ico (a i) (b i) := by
    have hne := (Finset.mem_filter.mp hi).2
    by_contra hn
    apply hne
    apply hS (a i) (b i)
    · change 0≤((F.left i).val:ℝ)
      exact_mod_cast (show (0:ℚ≥0)≤(F.left i).val from zero_le)
    · change ((F.left i).val:ℝ)≤((F.right i).val:ℝ)
      exact_mod_cast (F.ordered i)
    · change ((F.right i).val:ℝ)≤1
      exact_mod_cast (F.right i).property.le
    · intro u hu hu'
      exact hn ⟨u,hu,hu'⟩
  let cut (i : Fin F.n) : ℝ := if hi : i∈M then Classical.choose (hCut i hi) else 0
  have hCut' (i : Fin F.n) (hi : i∈M) : cut i∈S ∧ cut i∈Ico (a i) (b i) := by
    unfold cut
    rw [dite_eq_left hi]
    exact Classical.choose_spec (hCut i hi)
  change M.card≤S.card
  apply Finset.card_le_card_of_injOn cut
  · intro i hi
    exact (hCut' i hi).1
  · intro i hi j hj hij
    by_contra hne
    have h₁ := (hCut' i hi).2
    have h₂ := (hCut' j hj).2
    rw [←hij] at h₂
    exact Set.disjoint_left.mp (F.separated hne) h₁ h₂

/-- Taking a finite maximum uses the same cut budget, rather than
adding the separate bounds on different grids. -/
def orderedRationalFlipMax (A : Finset OrderedRationalFlipFamily) (w : OrderedSingleRationalRod) : ℕ :=
  A.sup (fun F=>orderedRationalFlipCount F w)

theorem orderedRationalFlipMax_le_size (A : Finset OrderedRationalFlipFamily)
    (w : OrderedSingleRationalRod) :
    orderedRationalFlipMax A w≤A.sup OrderedRationalFlipFamily.n := by
  exact Finset.sup_le (fun F hF=>(orderedRationalFlipCount_le_size F w).trans (Finset.le_sup hF))

theorem orderedRationalFlipMax_le_actual_cuts (A : Finset OrderedRationalFlipFamily)
    (S : Finset ℝ) (p : ℝ→Bool) (hS : orderedWorldlineHasFiniteCuts S p) :
    orderedRationalFlipMax A (fun q=>p (q.val:ℝ))≤S.card :=
  Finset.sup_le (fun F _=>orderedRationalFlipCount_le_actual_cuts F S p hS)

theorem orderedRationalFlipMax_finite {I : Type}
    (loc : OrderedWorldlineRationalTime→I) (A : Finset OrderedRationalFlipFamily) :
    OrderedFiniteRationalObservable (fun X : I→Bool=>(orderedRationalFlipMax A (X∘loc):ℝ)) := by
  let l (F : OrderedRationalFlipFamily) := Finset.univ.image (loc∘F.left)
  let r (F : OrderedRationalFlipFamily) := Finset.univ.image (loc∘F.right)
  let S := A.biUnion fun F=>l F∪r F
  let extend (v : S→Bool) (i : I) := if hi : i∈S then v ⟨i,hi⟩ else false
  refine ⟨S,fun v=>orderedRationalFlipMax A (extend v∘loc),?_⟩
  funext X
  congr 1
  unfold orderedRationalFlipMax
  apply Finset.sup_congr rfl
  intro F hF
  unfold orderedRationalFlipCount
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hleft : loc (F.left j)∈S := Finset.mem_biUnion.mpr ⟨F,hF,Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)⟩
  have hright : loc (F.right j)∈S := Finset.mem_biUnion.mpr ⟨F,hF,Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)⟩
  simp [Function.comp_apply,extend,hleft,hright,Finset.restrict_def]

theorem orderedAmbientRationalFlipMax_expectation {R : ℕ} (x : Site (2*R+1))
    (hR : 0<R) (hx : ¬criticalBoxBoundary R x) (wall : OrderedBoxWall) (pad : Bool)
    (g : ℝ≥0) (K : ℝ) (A : Finset OrderedRationalFlipFamily)
    [MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)] :
    (∫ X,(orderedRationalFlipMax A (orderedGlobalRationalRod (orderedCenteredPhysicalSite R x) X):ℝ)
      ∂orderedAmbientRationalGibbs R wall g K pad)≤Real.exp (8*|K|+2*(g:ℝ)) := by
  have hm : Measurable (fun z : OrderedSingleRationalRod=>(orderedRationalFlipMax A z:ℝ)) := by
    simpa only [Function.comp_id] using
      orderedFiniteRationalObservable_measurable (orderedRationalFlipMax_finite id A)
  have h := orderedAmbientRodObservable_firstMoment x hR hx wall pad g K
    (fun z=>(orderedRationalFlipMax A z:ℝ)) hm ((A.sup OrderedRationalFlipFamily.n : ℕ):ℝ) 1
    (by norm_num) (fun z=>Nat.cast_nonneg _) (fun z=>by exact_mod_cast orderedRationalFlipMax_le_size A z)
  rw [mul_one] at h
  apply h
  intro w
  let a := orderedSingletonSelected x
  let S := (Finset.univ.filter (fun i : Fin w.2.1=>(w.2.2 i).1=a)).image (fun i=>(w.2.2 i).2)
  have hcard : S.card≤orderedWorldlineTotalMarks w := by
    refine Finset.card_image_le.trans ?_
    unfold orderedWorldlineTotalMarks
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  rw [one_mul]
  exact_mod_cast (orderedRationalFlipMax_le_actual_cuts A S _ (orderedPoissonWorldline_cuts w a)).trans hcard

/-- Only *ordinary* finite-multitime convergence is used. No pre-existing
physical jump support, limiting count moment, or real-time law is assumed. -/
theorem orderedLimitRationalFlipMax_expectation (z : ℤ×ℤ) (wall : OrderedBoxWall)
    (pad : Bool) (g : ℝ≥0) (K : ℝ) (A : Finset OrderedRationalFlipFamily)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath)
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    (∫ X,(orderedRationalFlipMax A (orderedGlobalRationalRod z X):ℝ) ∂μ)≤
      Real.exp (8*|K|+2*(g:ℝ)) := by
  obtain ⟨S,F,hF⟩ := orderedRationalFlipMax_finite (fun t=>(z,t)) A
  have hc := hConv S F
  rw [←hF] at hc
  apply le_of_tendsto hc
  filter_upwards [orderedPhysicalSite_eventually_strictly_interior z] with R H
  obtain ⟨x,hR,hx,hz⟩ := H
  rw [←hz]
  exact orderedAmbientRationalFlipMax_expectation x hR hx wall pad g K A

end TFIMCKG
