module
public import TFIMCKG.PhysicalPolynomialSignal
public import TFIMCKG.PhysicalFilterCenter
public import TFIMCKG.PhysicalFilterLoss
/-! # The physical quasi-ground-state filter from a separated longitudinal signal
Here all three statements use the same actual finite sweep, physical insertion
and exact Gibbs vector. The claims about loss and vacuum leakage are separate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
open Polynomial
variable {L r : ℕ}

def sweepFilterFee (N m : ℕ) (η : ℝ) : ℝ :=
  4*((m:ℝ)+1)*m*(2*(N:ℝ)+2)*Real.sqrt (2*η)

theorem critical_physical_filter_at (K g B C a κ : ℝ) (b : Boundary) (hr : 0<r) (hL : r≤L)
    (x y : Site L) (c : List (List (SpinCellLabel L r))) (hnd : c.flatten.Nodup)
    (hc : ∀l∈c,l.Pairwise (fun u v => ¬paddedCellTouch b hr hL u v)) (m : ℕ)
    (hxy : m*(2*c.length+2)*(10*r)+5*r ≤ (tfimCutGraph L b).dist y x)
    (hκ₀ : 0≤κ) (hκ₁ : κ<1)
    (h : ∀u : SpinCellLabel L r,
      let k := (B*(((2*r)^2:ℕ):ℝ))⁻¹
      let q := physicalCellUpdate hr hL u k (fun z => tfimSiteCutParent L b K g z r)
      let f := physicalCellUpdate hr hL u k (tfimSiteParent L b K g)
      0≤q ∧ ‖q‖≤1 ∧ ‖f-q‖≤C*Real.exp (-a*(r:ℝ))) :
    let T := tfimCutSweep b hr hL K g B c
    let Ω := tfimGaussianGibbsVector L b K g
    let X := physicalMagneticRead x Ω
    let Y := physicalMagneticRead y Ω
    let Δ := sweepFilterFee c.flatten.length m (C*Real.exp (-a*(r:ℝ)))
    ∃ P : ℝ[X], (∀t,P.eval t=criticalChebyshevFilter m κ t) ∧
      let V := (aeval (star T*T) P) Y
      ‖inner ℂ X V-inner ℂ X Y‖≤Δ ∧ ‖inner ℂ Ω V‖≤Δ ∧
      ‖V‖^2-‖T V‖^2≤κ*‖V‖^2+(2*Real.exp (-(m:ℝ)*Real.sqrt κ))^2 := by
  let η := C*Real.exp (-a*(r:ℝ))
  let Ω := tfimGaussianGibbsVector L b K g
  let X := physicalMagneticRead x Ω
  let Y := physicalMagneticRead y Ω
  let T := tfimCutSweep b hr hL K g B c
  let W := ((m:ℝ)*(2*(c.flatten.length:ℝ)+2)*Real.sqrt (2*η))
  have hΩ : ‖Ω‖=1 := tfimGaussianGibbsVector_unit b K g
  have hY : ‖Y‖≤1 := ((physicalMagneticRead y).le_opNorm Ω).trans (by rw [hΩ,mul_one]; exact physicalMagneticRead_norm y)
  obtain ⟨P,hd,hp⟩ := exists_polynomial_eval_criticalChebyshevFilter m κ
  obtain ⟨p1,pb,_⟩ := criticalChebyshevFilter_bounds m hκ₀ hκ₁
  have h1 : P.eval 1=1 := (hp 1).trans p1
  have hb : ∀t∈Set.Icc (0:ℝ) 1, |P.eval t|≤1 := fun t ht => by rw [hp]; exact pb t ht
  have mode (j : ℕ) (hj : j≤m) : (j:ℝ)*(2*(c.flatten.length:ℝ)+2)*Real.sqrt (2*η)≤W := by dsimp [W]; gcongr
  have hsig := shifted_polynomial_read_error (star T*T) X Y P m (2*W) hd h1 hb (by
    intro j hj
    have sep : j*(2*c.length+2)*(10*r)+5*r ≤ (tfimCutGraph L b).dist y x :=
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj)) _).trans hxy
    have hw := tfim_cut_sweep_chebyshev_signal_at K g B C a b hr hL x y c hnd hc j sep h
    rw [show 2*C*Real.exp (-a*(r:ℝ)) = 2*η by dsimp [η]; ring] at hw
    exact hw.trans (by linarith [mode j hj]))
  have hvac := shifted_polynomial_read_error (star T*T) Ω Y P m W hd h1 hb (by
    intro j hj; exact (tfim_chebyshev_vacuum_at K g B η b hr hL c hnd j h Y hY).trans (mode j hj))
  have h0 : inner ℂ Ω Y=0 := physicalMagneticRead_centered b K g y
  rw [h0,sub_zero] at hvac
  have hT := (tfim_cut_sweep_center_at K g B η b hr hL c h).1
  let ε := 2*Real.exp (-(m:ℝ)*Real.sqrt κ)
  have he : 0≤ε := by dsimp [ε]; positivity
  have hsmall : ∀t∈Set.Icc (0:ℝ) (1-κ), |P.eval t|≤ε := by
    intro t ht; rw [hp]; exact criticalChebyshevFilter_sqrt_decay m hκ₀ hκ₁ ht
  have hloss := physical_polynomial_filter_loss T hT P hκ₀ he hsmall Y
  refine ⟨P,hp,hsig.trans_eq ?_,hvac.trans ?_,hloss.trans ?_⟩
  · dsimp [W,sweepFilterFee]; ring
  · dsimp [W,sweepFilterFee]; nlinarith [mul_nonneg (by positivity : 0≤((m:ℝ)+1)) (show 0≤(m:ℝ)*(2*(c.flatten.length:ℝ)+2)*Real.sqrt (2*η) by positivity)]
  · change κ*‖((aeval (star T*T)) P) Y‖^2 + ε^2*‖Y‖^2 ≤ κ*‖((aeval (star T*T)) P) Y‖^2 + ε^2
    apply add_le_add le_rfl
    have hY2 : ‖Y‖^2≤1 := by simpa using (sq_le_sq₀ (norm_nonneg Y) zero_le_one).mpr hY
    exact (mul_le_mul_of_nonneg_left hY2 (sq_nonneg ε)).trans_eq (mul_one _)
end TFIMCKG
