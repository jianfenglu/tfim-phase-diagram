module
public import TFIMCKG.CriticalPhysicalFilter
public import TFIMCKG.CriticalFilterQuotient
public import TFIMCKG.PhysicalSweepSchedule
/-! # Physical critical-gap upper bound from a separated two-point signal
The constants are those of uniform locality; all operators, traces, norms,
insertion vectors, and the colored schedule are supplied by the actual family.
Only the two-point signal and elementary restrictions on the scalar cut radius
and filter are used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
open Polynomial
variable {L r : ℕ}

def tfimSeparatedSignal (L : ℕ) (b : Boundary) (K g : ℝ) (x y : Site L) : ℝ :=
  let Ω := tfimGaussianGibbsVector L b K g
  ‖inner ℂ (physicalMagneticRead x Ω) (physicalMagneticRead y Ω)‖

theorem tfim_separated_signal_critical_gap (K g : ℝ) :
    ∃ B C a : ℝ, 0<B ∧ 0≤C ∧ 0<a ∧ ∀ {L r : ℕ} (b : Boundary) (_hr : 0<r) (_hL : r≤L)
      (x y : Site L) (m : ℕ) (κ : ℝ) (_hκ₀ : 0≤κ) (_hκ₁ : κ≤1/8),
      let s := tfimSeparatedSignal L b K g x y
      let N := (L/r)^2
      let η := C*Real.exp (-a*(r:ℝ))
      0<s → m*(2*842+2)*(10*r)+5*r ≤ (tfimCutGraph L b).dist y x →
      sweepFilterFee N m η ≤ s/16 → (N:ℝ)*η≤1/16 →
      (2*Real.exp (-(m:ℝ)*Real.sqrt κ))^2≤κ*(s/2)^2 →
      tfimGaussianKMSGap L b K g ≤ 16*(B*(((2*r)^2:ℕ):ℝ))*(2*842^2*κ+(N:ℝ)*η) := by
  obtain ⟨B,C,a,hB,hC,ha,h⟩ := tfim_physical_cell_sweep K g
  refine ⟨B,C,a,hB,hC,ha,?_⟩
  intro L r b hr hL x y m κ hκ₀ hκ₁ s N η hs hxy hΔ hn he
  let Ω := tfimGaussianGibbsVector L b K g
  let X := physicalMagneticRead x Ω
  let Y := physicalMagneticRead y Ω
  let Δ := sweepFilterFee N m η
  obtain ⟨c,hdepth,hcount,hnd,hall,hpar⟩ := exists_physical_sweep_schedule b hr hL
  let T := tfimCutSweep b hr hL K g B c
  have hq := fun u => ((h hr hL b []).1 u).2.2
  have hxy' : m*(2*c.length+2)*(10*r)+5*r ≤ (tfimCutGraph L b).dist y x := by rw [hdepth]; exact hxy
  obtain ⟨P,_,hsig,hvac,hloss⟩ := critical_physical_filter_at K g B C a κ b hr hL x y c hnd hpar m hxy' hκ₀ (by linarith) hq
  let V := (aeval (star T*T) P) Y
  let Z := T V
  let W := Z-(inner ℂ Ω Z) • Ω
  rw [hcount] at hsig hvac
  change ‖inner ℂ X V-inner ℂ X Y‖≤Δ at hsig
  change ‖inner ℂ Ω V‖≤Δ at hvac
  change ‖V‖^2-‖Z‖^2≤κ*‖V‖^2+(2*Real.exp (-(m:ℝ)*Real.sqrt κ))^2 at hloss
  have hΩ : ‖Ω‖=1 := tfimGaussianGibbsVector_unit b K g
  have hX : ‖X‖≤1 := ((physicalMagneticRead x).le_opNorm Ω).trans (by rw [hΩ,mul_one]; exact physicalMagneticRead_norm x)
  have hsv : s≤‖V‖+Δ := by
    have hV : ‖inner ℂ X V‖ ≤ ‖V‖ := (norm_inner_le_norm ..).trans (by simpa using mul_le_mul_of_nonneg_right hX (norm_nonneg V))
    have H := norm_le_norm_sub_add (inner ℂ X Y) (inner ℂ X V)
    rw [norm_sub_rev] at H; change ‖inner ℂ X Y‖≤_; linarith
  obtain ⟨hT,hcenter⟩ := tfim_cut_sweep_center_at K g B η b hr hL c hq
  have hzv : ‖Z‖≤‖V‖ := (T.le_opNorm V).trans (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg V))
  have hcen := hcenter V
  rw [hcount] at hcen
  change ‖inner ℂ Ω Z-inner ℂ Ω V‖≤(N:ℝ)*η*‖V‖ at hcen
  have hctr : ‖Z‖≤‖W‖+((N:ℝ)*η*‖V‖+Δ) := by
    have hΩZ := (norm_le_norm_sub_add (inner ℂ Ω Z) (inner ℂ Ω V)).trans (add_le_add hcen hvac)
    have hz := norm_le_norm_sub_add Z ((inner ℂ Ω Z) • Ω)
    rw [norm_smul,hΩ,mul_one] at hz
    exact hz.trans (add_le_add le_rfl hΩZ)
  let A := B*(((2*r)^2:ℕ):ℝ)
  have hA : 0<A := by dsimp [A]; positivity
  have hcard : Fintype.card (SpinCellLabel L r)=N := by simp [N,SpinCellLabel,pow_two]
  have hR := tfim_cut_sweep_true_rayleigh_at K g B η b hr hL hB c hnd hall hq V
  rw [hcard] at hR
  change A⁻¹*tfimGaussianKMSGap L b K g*‖W‖^2≤(842:ℝ)^2*(‖V‖^2-‖Z‖^2)+(N:ℝ)*η*‖Z‖^2 at hR
  have hn0 : 0≤(N:ℝ)*η := by dsimp [η]; positivity
  have hh := critical_filter_quotient hs hΔ hκ₀ hκ₁ he hn0 hn (sq_nonneg (842:ℝ)) hsv (norm_nonneg Z) hzv hctr hloss hR
  have hfin := mul_le_mul_of_nonneg_left hh hA.le
  rwa [←mul_assoc,mul_inv_cancel₀ hA.ne',one_mul,show A*(16*(2*842^2*κ+(N:ℝ)*η))=16*A*(2*842^2*κ+(N:ℝ)*η) by ring] at hfin
end TFIMCKG
