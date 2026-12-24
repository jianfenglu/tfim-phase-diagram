module
public import TFIMCKG.OrderedAnnulusRoundedSide

/-! A uniform residual link along any inset side. Its geometry and
rate are original mesh events rather than a new abstract supplier. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

local instance (priority := high) orderedAnnulusShortHorDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

def orderedAnnulusSeamPoint (j M q x y : ℕ) : OrderedSquareMeshVertex j M :=
  orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*j) M).toEmbedding q
    (orderedAnnulusSeamAnchor (2*j) (2*j) M x y 0 0)

theorem orderedAnnulusSeamPoint_eq_anchor (j M q x y step i : ℕ) :
    orderedAnnulusSeamPoint j M q (x+i*step) y =
      orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*j) M).toEmbedding q
        (orderedAnnulusSeamAnchor (2*j) (2*j) M x y step i) := by
  unfold orderedAnnulusSeamPoint orderedAnnulusSeamAnchor
  simp

theorem orderedAnnulusSeamPoint_translation {j M n h x y : ℕ}
    (q : ℕ) (hx : x+n ≤ 2*j) (hy : y+h ≤ 2*j) (u : OrderedRectSite n h) :
    orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*j) M).toEmbedding q
      (orderedRectTranslateMeshSites M hx hy (u,0)) =
      orderedAnnulusSeamPoint j M q (x+u.1.val) (y+u.2.val) := by
  unfold orderedAnnulusSeamPoint
  congr 1
  refine Prod.ext ?_ rfl
  refine Prod.ext ?_ ?_ <;> apply Fin.ext
  · have h0 := u.1.isLt
    have h1 := (orderedAnnulusSeamAnchor_val (M:=M) (N:=2*j) (H:=2*j) (x+u.1.val) (y+u.2.val) 0 0
      (by omega) (by have := u.2.isLt; omega)).1
    change x+u.1.val = _
    rw [h1]
    omega
  · have h0 := u.2.isLt
    have h1 := (orderedAnnulusSeamAnchor_val (M:=M) (N:=2*j) (H:=2*j) (x+u.1.val) (y+u.2.val) 0 0
      (by have := u.1.isLt; omega) (by omega)).2
    exact h1.symm

def orderedAnnulusLineRate (K g : ℝ) (D : ℕ) : ℝ :=
  Real.exp (-2*g*((D:ℝ)+1))*(1-Real.exp (-K))^D

theorem orderedAnnulusLineRate_nonneg {K g : ℝ} (hK : 0 ≤ K) (D : ℕ) :
    0 ≤ orderedAnnulusLineRate K g D := by
  unfold orderedAnnulusLineRate
  exact mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK))) _)

theorem orderedAnnulusLineRate_antitone {K g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) :
    Antitone (orderedAnnulusLineRate K g) := by
  intro u v huv
  unfold orderedAnnulusLineRate
  have hR : 0 ≤ 1-Real.exp (-K) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK))
  have hU : 1-Real.exp (-K) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  apply mul_le_mul _ (pow_le_pow_of_le_one hR hU huv) (pow_nonneg hR _)
    (Real.exp_pos _).le
  have hh : (u:ℝ) ≤ (v:ℝ) := by exact_mod_cast huv
  exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh hg])

theorem orderedAnnulusLineRate_horizontal {K g : ℝ} (n : ℕ) :
    Real.exp (-2*g*(Fintype.card (OrderedRectSite n 0):ℝ)) *
        (1-Real.exp (-K))^Fintype.card (OrderedRectBond n 0) = orderedAnnulusLineRate K g n := by
  simp [OrderedRectSite,OrderedRectBond,orderedAnnulusLineRate]

/-- Exact conditional rate of a bounded residual horizontal link.
Its length may be zero, and traversal in either direction is allowed. -/
theorem orderedAnnulusShortHorizontal_rate {j w M a b y D : ℕ}
    {G : Type*} [Fintype G] (ha₀ : 0 < a) (hb₀ : 0 < b)
    (ha₁ : a < 2*j) (hb₁ : b < 2*j) (hy₀ : 0 < y) (hy₁ : y < w) (hw : w ≤ j)
    (hDa : a ≤ b+D) (hDb : b ≤ a+D) (q : ℕ)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (s d : G → OrderedSquareMeshVertex j M) (J : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (ext : G → Bool)
    (hExt : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d) (orderedAnnulusRectStrength (2*j) (2*j) M K g J)) ext) :
    orderedAnnulusLineRate K g D ≤
    orderedFKWeightedEvent
      (fun z => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusRectStrength (2*j) (2*j) M K g J) (z,ext))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusMeshMask w a') (orderedAnnulusSeamPoint j M q a y) (orderedAnnulusSeamPoint j M q b y)) := by
  let x := min a b
  let n := max a b-x
  have hx₀ : 0 < x := by dsimp [x]; omega
  have hx₁ : x+n < 2*j := by dsimp [x,n]; omega
  have hy' : y+0 ≤ 2*j := by omega
  have hx' : x+n ≤ 2*j := hx₁.le
  have hD : n ≤ D := by dsimp [x,n]; omega
  have h := orderedAnnulusAxisConnector_supported (n:=n) (h:=0) (x:=x) (y:=y)
    hx₀ hy₀ hx₁ (by omega) hw hx' hy' q K g hK hg s d J hJ ext hExt
  dsimp only at h
  rw [orderedAnnulusLineRate_horizontal,orderedAnnulusSeamPoint_translation,
    orderedAnnulusSeamPoint_translation] at h
  have h' := (orderedAnnulusLineRate_antitone hK hg.le hD).trans h
  have hmin : x+((0,0):OrderedRectSite n 0).1.val = min a b := by simp [x]
  have hmax : x+((Fin.last n,Fin.last 0):OrderedRectSite n 0).1.val = max a b := by
    simp [x,n]
  have h0 : y+((0,0):OrderedRectSite n 0).2.val = y := by simp
  have h1 : y+((Fin.last n,Fin.last 0):OrderedRectSite n 0).2.val = y := by simp
  rw [hmax,hmin,h0,h1] at h'
  by_cases hab : a ≤ b
  · simpa [min_eq_left hab,max_eq_right hab] using h'
  · have hba : b ≤ a := by omega
    rw [min_eq_right hba,max_eq_left hba] at h'
    have he (a' : OrderedSquareMeshEdge j M → Bool) :
        fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
          (orderedAnnulusMeshMask w a') (orderedAnnulusSeamPoint j M q b y)
          (orderedAnnulusSeamPoint j M q a y) =
        fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
          (orderedAnnulusMeshMask w a') (orderedAnnulusSeamPoint j M q a y)
          (orderedAnnulusSeamPoint j M q b y) :=
      propext ⟨fun h => Relation.EqvGen.symm _ _ h,fun h => Relation.EqvGen.symm _ _ h⟩
    simpa only [he] using h'

end TFIMCKG
