module
public import TFIMCKG.PhysicalFlagWalk

/-! # Physical separated-spin estimate for every shifted Chebyshev mode
This is the dynamical input in (13), with literal CKG local terms, normalized
Gibbs vector, magnetic insertions and the actual undilated positive square.
All constants, cutoff radii, depth, word length and separation are explicit.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
open Polynomial
variable {L r : ℕ}

/-- Finite, normalized physical sweep (interaction parameters enter only
through the actual CKG site or cut site terms). -/
def tfimCutSweep (b : Boundary) (hr : 0<r) (hL : r≤L) (K g B : ℝ) (c : List (List (SpinCellLabel L r))) : TFIMCellOp L :=
  (c.flatten.map fun u => physicalCellUpdate hr hL u (B*(((2*r)^2:ℕ):ℝ))⁻¹
    (fun z => tfimSiteCutParent L b K g z r)).prod

theorem tfim_cut_sweep_chebyshev_signal_at (K g B C a : ℝ) (b : Boundary) (hr : 0<r) (hL : r≤L)
    (x y : Site L) (c : List (List (SpinCellLabel L r))) (hnd : c.flatten.Nodup)
    (hc : ∀l∈c, l.Pairwise (fun u v => ¬paddedCellTouch b hr hL u v)) (n : ℕ)
    (hxy : n*(2*c.length+2)*(10*r)+5*r ≤ (tfimCutGraph L b).dist y x)
    (h : ∀u : SpinCellLabel L r,
      let k := (B*(((2*r)^2:ℕ):ℝ))⁻¹
      let q := physicalCellUpdate hr hL u k (fun z => tfimSiteCutParent L b K g z r)
      let f := physicalCellUpdate hr hL u k (tfimSiteParent L b K g)
      0≤q ∧ ‖q‖≤1 ∧ ‖f-q‖≤C*Real.exp (-a*(r:ℝ))) :
    let T := tfimCutSweep b hr hL K g B c
    let Ω := tfimGaussianGibbsVector L b K g
    let X := physicalMagneticRead x Ω
    let Y := physicalMagneticRead y Ω
    ‖inner ℂ X ((aeval (2*(star T*T)-1) (Polynomial.Chebyshev.T ℤ (n:ℤ))) Y) - inner ℂ X Y‖ ≤
      2*(n:ℝ)*(2*(c.flatten.length:ℝ)+2)*Real.sqrt (2*C*Real.exp (-a*(r:ℝ))) := by
  let q := fun u => physicalCellUpdate hr hL u (B*(((2*r)^2:ℕ):ℝ))⁻¹ (fun z => tfimSiteCutParent L b K g z r)
  let Ω := tfimGaussianGibbsVector L b K g
  let X := physicalMagneticRead x Ω
  let Y := physicalMagneticRead y Ω
  let T := tfimCutSweep b hr hL K g B c
  let p := flagWalkLayers c n
  have hsym (i j : SpinCellLabel L r) : paddedCellTouch b hr hL i j → paddedCellTouch b hr hL j i := by
    rintro (e|z)
    · exact Or.inl e.symm
    · exact Or.inr fun h => z h.symm
  have hsep : p.length*(10*r)+5*r ≤ (tfimCutGraph L b).dist y x := by
    dsimp only [p]; rw [(flagWalkLayers_size c n).1]; exact hxy
  have hraw := tfim_physical_flag_light_cone_at K g B C a hr hL b x y p (flagWalkLayers_parallel _ hsym c hc n) hsep h
  change ‖inner ℂ (cellFlagAmplify (physicalMagneticRead x) (cellFlagVacuum Ω))
      (flagCircuit q (flagLayerWord p) (cellFlagAmplify (physicalMagneticRead y) (cellFlagVacuum Ω))) -
    inner ℂ (cellFlagAmplify (physicalMagneticRead x) (cellFlagVacuum (I:=SpinCellLabel L r) Ω))
      (cellFlagAmplify (physicalMagneticRead y) (cellFlagVacuum Ω))‖ ≤ _ at hraw
  rw [cellFlagAmplify_vacuum,cellFlagAmplify_vacuum] at hraw
  change ‖inner ℂ (cellFlagVacuum X) (flagCircuit q (flagLayerWord (flagWalkLayers c n)) (cellFlagVacuum Y)) -
    inner ℂ (cellFlagVacuum (I:=SpinCellLabel L r) X) (cellFlagVacuum Y)‖ ≤ _ at hraw
  rw [flagWalkLayers_signal_eq_chebyshev c q hnd (fun u => (h u).1) (fun u => (h u).2.1) n X Y,
    cellFlagVacuum_inner] at hraw
  have hb : (cellFlagVacuum (I:=SpinCellLabel L r) Y) (fun _ => false)=Y := cellFlagRead_embed (I:=SpinCellLabel L r) Y
  rw [hb] at hraw
  apply hraw.trans_eq
  dsimp only [p]; rw [(flagWalkLayers_size c n).2]; push_cast; ring

/-- No certificate for the cut rates is assumed here: the constants are
those certified for the normalized original Gaussian CKG family. -/
theorem tfim_cut_sweep_chebyshev_signal (K g : ℝ) :
    ∃ B C a : ℝ,0<B ∧ 0≤C ∧ 0<a ∧ ∀ {L r : ℕ} (b : Boundary) (hr : 0<r) (hL : r≤L)
      (x y : Site L) (c : List (List (SpinCellLabel L r))) (_hnd : c.flatten.Nodup)
      (_hc : ∀l∈c,l.Pairwise (fun u v => ¬paddedCellTouch b hr hL u v)) (n : ℕ)
      (_hxy : n*(2*c.length+2)*(10*r)+5*r ≤ (tfimCutGraph L b).dist y x),
      let T := tfimCutSweep b hr hL K g B c
      let Ω := tfimGaussianGibbsVector L b K g
      let X := physicalMagneticRead x Ω
      let Y := physicalMagneticRead y Ω
      ‖inner ℂ X ((aeval (2*(star T*T)-1) (Polynomial.Chebyshev.T ℤ (n:ℤ))) Y) - inner ℂ X Y‖ ≤
        2*(n:ℝ)*(2*(c.flatten.length:ℝ)+2)*Real.sqrt (2*C*Real.exp (-a*(r:ℝ))) := by
  obtain ⟨B,C,a,hB,hC,ha,h⟩ := tfim_physical_cell_sweep K g
  refine ⟨B,C,a,hB,hC,ha,?_⟩
  intro L r b hr hL x y c hnd hc n hxy
  exact tfim_cut_sweep_chebyshev_signal_at K g B C a b hr hL x y c hnd hc n hxy (fun u => ((h hr hL b []).1 u).2.2)
end TFIMCKG
