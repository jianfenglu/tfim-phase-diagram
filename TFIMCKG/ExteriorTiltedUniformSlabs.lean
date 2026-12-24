module
public import TFIMCKG.ExteriorTiltedSlabIteration

/-! Explicit finite radial/time mesh for Proposition 6.4, with no
supremum over an unbounded space of fields. Integer truncation is paid
in the initial radius and in the mesh-time bound, not in the exponent. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set

def exteriorTiltSlabCount (R W : ℕ) : ℕ := R/(2*W)

def exteriorTiltSlabRadius (R W k : ℕ) : ℕ :=
  (R-(exteriorTiltSlabCount R W)*W)+k*W

theorem exterior_tilt_mesh_radius (R W : ℕ) (hW : 0<W) :
    let n := exteriorTiltSlabCount R W
    let rad := exteriorTiltSlabRadius R W
    R≤2*rad 0 ∧ rad n=R ∧
      (∀k<n,rad (k+1)=rad k+W ∧ rad (k+1)≤R) := by
  intro n rad
  have hp : n*(2*W)≤R := Nat.div_mul_le_self R _
  have hp' : 2*(n*W)≤R := by
    calc
      _ = n*(2*W) := by ring
      _ ≤ R := hp
  have hnW : n*W≤R := by omega
  have hEnd : rad n=R := by
    change (R-n*W)+n*W=R
    exact Nat.sub_add_cancel hnW
  refine ⟨?_,hEnd,?_⟩
  · change R≤2*((R-n*W)+0*W)
    omega
  · intro k hk
    have he : rad (k+1)=rad k+W := by simp [rad,exteriorTiltSlabRadius,Nat.add_mul,Nat.add_assoc]
    have hh : rad (k+1)≤rad n := by
      unfold rad exteriorTiltSlabRadius
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    exact ⟨he,hh.trans_eq hEnd⟩

theorem exterior_tilt_mesh_time (R W : ℕ) (hW : 0<W) (hR : 4*W≤R)
    (τ : ℝ) (hτ : 0≤τ) :
    let n := exteriorTiltSlabCount R W
    let h := τ/(n:ℝ)
    0<n ∧ 0≤h ∧ (n:ℝ)*h=τ ∧ h≤4*(W:ℝ)*τ/(R:ℝ) := by
  intro n h
  have hD : 0<2*W := by positivity
  have hN : 0<n := by
    change 0<R/(2*W)
    exact Nat.div_pos (by omega) hD
  have hr : 0<R := by omega
  have hf : R<(n+1)*(2*W) := by
    exact (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self n)
  have hx : (n+1)*(2*W)≤4*(n*W) := by
    calc
      _ = (n+1)*(2*W) := rfl
      _ ≤ (n+n)*(2*W) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hR' : (R:ℝ)≤4*((n:ℝ)*(W:ℝ)) := by exact_mod_cast (hf.le.trans hx)
  have hn : 0<(n:ℝ) := by exact_mod_cast hN
  have hr' : 0<(R:ℝ) := by exact_mod_cast hr
  refine ⟨hN,div_nonneg hτ hn.le,?_ ,?_⟩
  · unfold h
    field_simp [hn.ne']
  · unfold h
    apply (div_le_div_iff₀ hn hr').mpr
    nlinarith only [mul_le_mul_of_nonneg_left hR' hτ]

/-- The long-time bound of the finite-slab ledger, at explicit physical
times and radii. This does not replace the short-slab operator bound. -/
theorem exterior_tilt_planar_mesh_iterate {E : ℕ→Type*}
    (a : ∀k,E k→ℝ) (R W : ℕ) (hW : 0<W) (hR : 4*W≤R)
    (τ K ε : ℝ) (hτ : 0≤τ) (hK : 0≤K) (hε : 0≤ε)
    (h0 : ∀x,a 0 x≤0)
    (hStep :
      let n := exteriorTiltSlabCount R W
      let h := τ/(n:ℝ)
      ∀k<n,∀x : E (k+1),∃ y : E k,a (k+1) x≤(a k y+h*ε)*Real.exp (h*K)) :
    ∀x : E (exteriorTiltSlabCount R W),a _ x≤τ*ε*Real.exp (τ*K) := by
  let n := exteriorTiltSlabCount R W
  let h := τ/(n:ℝ)
  obtain ⟨_,hh,hT,_⟩ := exterior_tilt_mesh_time R W hW hR τ hτ
  have hi := exterior_tilted_slab_iterate a n (τ/(n:ℝ)) K ε hh hK hε h0 hStep n le_rfl
  rw [hT] at hi
  exact hi

end TFIMCKG
