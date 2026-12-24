module
public import TFIMCKG.CriticalSquareEmbedding
public import TFIMCKG.SpinBallGrowth
public import TFIMCKG.CriticalPhysicalRates

/-! Exact spatial distance from the center of a non-wrapping square. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

private theorem intCircBound {N : ℕ} {x y : ℕ} {k d : ℤ}
    (hcast : (x : ZMod N) + k = y)
    (hk : |k| ≤ d) (hspan : 2 * |(y:ℤ) - x| ≤ (N:ℤ)) :
    |(y:ℤ)-x| ≤ d := by
  by_contra! hn
  have hcast' : (((x:ℤ) + k : ℤ) : ZMod N) = ((y:ℤ) : ZMod N) := by
    simpa only [Int.cast_add, Int.cast_natCast] using hcast
  have hdv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast'
  have hlt : |(y:ℤ) - ((x:ℤ) + k)| < (N:ℤ) := by
    calc
      _ = |((y:ℤ)-x) + (-k)| := by congr 1; ring
      _ ≤ |(y:ℤ)-x| + |-k| := abs_add_le _ _
      _ < (N:ℤ) := by rw [abs_neg]; omega
  have he : (y:ℤ)-((x:ℤ)+k) = 0 := by
    by_contra hne
    have hnice := Int.natAbs_le_of_dvd_ne_zero hdv hne
    rw [Int.natAbs_natCast] at hnice
    have hcastN : (N:ℤ) ≤ (Int.natAbs ((y:ℤ)-((x:ℤ)+k)) : ℤ) := by exact_mod_cast hnice
    rw [Int.natCast_natAbs] at hcastN
    exact (not_lt_of_ge hcastN) hlt
  have hk' : (y:ℤ)-x = k := by omega
  exact (not_lt_of_ge (hk' ▸ hk)) hn

theorem tfimGraph_dist_ge_first_coordinate {N : ℕ} (b : Boundary) (x y : Site N)
    (hspan : 2*|(y.1.val : ℤ)-x.1.val| ≤ (N:ℤ)) :
    |(y.1.val:ℤ)-x.1.val| ≤ ((tfimCutGraph N b).dist x y : ℤ) := by
  obtain ⟨w,hw⟩ := (tfimCutGraph_reachable b x y).exists_walk_length_eq_dist
  obtain ⟨k,l,hk,hl,hx,hy⟩ := mod_shift_of_walk b w
  rw [← hw]
  exact intCircBound hx hk hspan

theorem tfimGraph_dist_ge_second_coordinate {N : ℕ} (b : Boundary) (x y : Site N)
    (hspan : 2*|(y.2.val : ℤ)-x.2.val| ≤ (N:ℤ)) :
    |(y.2.val:ℤ)-x.2.val| ≤ ((tfimCutGraph N b).dist x y : ℤ) := by
  obtain ⟨w,hw⟩ := (tfimCutGraph_reachable b x y).exists_walk_length_eq_dist
  obtain ⟨k,l,hk,hl,hx,hy⟩ := mod_shift_of_walk b w
  rw [← hw]
  exact intCircBound hy hl hspan

def criticalBoxCenter (r : ℕ) : Site (2*r+1) :=
  (⟨r,by omega⟩,⟨r,by omega⟩)

def criticalBoxBoundary (r : ℕ) (y : Site (2*r+1)) : Prop :=
  y.1.val = 0 ∨ y.1.val = 2*r ∨ y.2.val = 0 ∨ y.2.val = 2*r

theorem criticalBoxBoundary_separates {r N : ℕ} (h : 2*r+1 ≤ N) (b : Boundary)
    (y : Site (2*r+1)) (hy : criticalBoxBoundary r y) :
    r ≤ (tfimCutGraph N b).dist (upperSquareSiteEmbedding h (criticalBoxCenter r))
      (upperSquareSiteEmbedding h y) := by
  let a := upperSquareSiteEmbedding h (criticalBoxCenter r)
  let z := upperSquareSiteEmbedding h y
  have h₁ : |(z.1.val:ℤ)-a.1.val| ≤ (r:ℤ) := by
    change |(y.1.val:ℤ)-r| ≤ (r:ℤ)
    have hl := y.1.isLt
    apply abs_le.mpr
    constructor <;> omega
  have h₂ : |(z.2.val:ℤ)-a.2.val| ≤ (r:ℤ) := by
    change |(y.2.val:ℤ)-r| ≤ (r:ℤ)
    have hl := y.2.isLt
    apply abs_le.mpr
    constructor <;> omega
  have hd₁ := tfimGraph_dist_ge_first_coordinate b a z (by omega : 2*|(z.1.val:ℤ)-a.1.val| ≤ (N:ℤ))
  have hd₂ := tfimGraph_dist_ge_second_coordinate b a z (by omega : 2*|(z.2.val:ℤ)-a.2.val| ≤ (N:ℤ))
  change r ≤ (tfimCutGraph N b).dist a z
  change |(y.1.val:ℤ)-r| ≤ ((tfimCutGraph N b).dist a z : ℤ) at hd₁
  change |(y.2.val:ℤ)-r| ≤ ((tfimCutGraph N b).dist a z : ℤ) at hd₂
  unfold criticalBoxBoundary at hy
  rcases hy with hy|hy|hy|hy
  · rw [hy, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hd₁
    exact_mod_cast hd₁
  · rw [hy, Nat.cast_mul, Nat.cast_ofNat, show (2:ℤ)*r-r = (r:ℤ) by ring, abs_of_nonneg (by positivity)] at hd₁
    exact_mod_cast hd₁
  · rw [hy, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hd₂
    exact_mod_cast hd₂
  · rw [hy, Nat.cast_mul, Nat.cast_ofNat, show (2:ℤ)*r-r = (r:ℤ) by ring, abs_of_nonneg (by positivity)] at hd₂
    exact_mod_cast hd₂

theorem criticalSpanningSignal_of_square_shell (K g c : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (hc : 0 < c)
    (hs : ∀ r : ℕ, 2 ≤ r → ∃ y : Site (2*r+1), criticalBoxBoundary r y ∧
      c / ((r : ℝ)+1) ≤ criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) y)
    (L : ℕ) (hL : 8 ≤ L) (b : Boundary) :
    ∃ x y : Site L,
      (1/8 : ℝ)*(L:ℝ) ≤ ((tfimCutGraph L b).dist y x:ℝ) ∧
      c/(L:ℝ) ≤ |criticalBornCorrelation L b K g x y| := by
  let r : ℕ := L/4
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hb : 2*r+1 ≤ L := by dsimp [r]; omega
  have hrate : L ≤ 8*r := by dsimp [r]; omega
  obtain ⟨y,hy,hpair⟩ := hs r hr
  let O := upperSquareSiteEmbedding hb (criticalBoxCenter r)
  let Y := upperSquareSiteEmbedding hb y
  refine ⟨O,Y,?_,?_⟩
  · have hd := criticalBoxBoundary_separates hb b y hy
    have hcast : (r:ℝ) ≤ ((tfimCutGraph L b).dist O Y : ℝ) := by exact_mod_cast hd
    rw [SimpleGraph.dist_comm]
    have hb' : (L:ℝ) ≤ 8*(r:ℝ) := by exact_mod_cast hrate
    linarith
  · have hcomp := criticalBornCorrelation_le_upperSquare hb b K g hK hg (criticalBoxCenter r) y
    have hlen : (r:ℝ)+1 ≤ (L:ℝ) := by exact_mod_cast (by omega : r+1 ≤ L)
    exact (div_le_div_of_nonneg_left hc.le (by positivity) hlen).trans
      (hpair.trans (hcomp.trans (le_abs_self _)))
end TFIMCKG
