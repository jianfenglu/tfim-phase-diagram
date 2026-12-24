module
public import TFIMCKG.ExteriorClockWindowTuning

/-! The quadratic exponent in (4.4) with the actual Gaussian frequency
price. The only t-dependent term in the exponent is (2\pi |t|). -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

def exteriorClockCapExponent : ℝ :=
  1+2* |(2*Real.pi*gaussianNormalization)⁻¹| * exteriorClockProposalScale

def exteriorClockEnergyExponent (R : ℝ) : ℝ :=
  2*exteriorClockCapExponent+6*R+1+2* |(2*Real.pi*gaussianNormalization)⁻¹|+(R+1)^2/2

def exteriorClockInverseExponent (K g : ℝ) : ℝ := 1+Real.log 4+10*max |K| |g|

def exteriorClockLocalExponent (K g : ℝ) : ℝ :=
  (Real.log 4)+(Real.log 4+2*Real.pi+(2*Real.pi)^2) +
    (exteriorClockEnergyExponent (exteriorClockLinearW K g)+exteriorClockInverseExponent K g)/2

theorem exterior_clock_le_exp (x : ℝ) : x≤Real.exp x := by linarith only [Real.add_one_le_exp x]

theorem exterior_clockStripConstant_exp (t : ℝ) :
    exteriorClockStripConstant t=Real.exp (Real.log 4+2*Real.pi+(2*Real.pi)^2+2*Real.pi* |t|) := by
  rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)]
  unfold exteriorClockStripConstant
  ring

theorem exterior_clock_inverse_window (N : ℕ) (K g : ℝ) {ζ : ℝ} (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    (exteriorClockTunedw N K g ζ)⁻¹≤
      Real.exp (exteriorClockInverseExponent K g*exteriorClockSize N ζ) := by
  let M := 10*max |K| |g|
  let S := exteriorClockSize N ζ
  obtain ⟨hS,hNS,hζl⟩ := exterior_clockSize_props N hζ hζ₁
  have hM : 0≤M := by unfold M;positivity
  have hL : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  have hζE : Real.exp (Real.log (1/ζ))=1/ζ := Real.exp_log (by positivity)
  have hP : (4:ℝ)^N=Real.exp ((N:ℝ)*Real.log 4) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<4)]
  unfold exteriorClockTunedw
  rw [inv_div]
  change 4*(4:ℝ)^N*(1+M*(N:ℝ))/ζ≤_
  calc
    _ ≤ 4*(4:ℝ)^N*Real.exp (M*(N:ℝ))*(1/ζ) := by
      rw [one_div,←div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ hζ.le
      exact mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (M*(N:ℝ)))
        (by positivity)
    _ = Real.exp (Real.log 4+(N:ℝ)*Real.log 4+M*(N:ℝ)+Real.log (1/ζ)) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4),hζE,hP]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      change Real.log 4+(N:ℝ)*Real.log 4+M*(N:ℝ)+Real.log (1/ζ)≤(1+Real.log 4+M)*S
      have hN' : 1+(N:ℝ)≤S := by dsimp [S,exteriorClockSize];linarith only [hζl]
      have hz' : Real.log (1/ζ)≤S := by dsimp [S,exteriorClockSize];linarith [Nat.cast_nonneg (α:=ℝ) N]
      nlinarith only [mul_nonneg hL (sub_nonneg.mpr hN'),mul_nonneg hM (sub_nonneg.mpr hNS),hz']

theorem exterior_clock_cap_exp {W : ℝ} (hW : 0≤W) :
    exteriorClockEndpointCap W ≤ Real.exp (exteriorClockCapExponent+2*W) := by
  let C := 2* |(2*Real.pi*gaussianNormalization)⁻¹| * exteriorClockProposalScale
  have hC : 0≤C := by unfold C exteriorClockProposalScale;positivity
  unfold exteriorClockEndpointCap
  refine max_le (Real.one_le_exp (by change 0≤1+C+2*W;linarith)) ?_
  calc
    _ = C*W*Real.exp (W/2+1/4) := by unfold C;ring
    _ ≤ Real.exp C*Real.exp W*Real.exp (W/2+1/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (exterior_clock_le_exp _) (exterior_clock_le_exp _) hW (by positivity))
        (by positivity)
    _ = Real.exp (C+W+(W/2+1/4)) := by rw [Real.exp_add (C+W),Real.exp_add C W]
    _ ≤ _ := Real.exp_le_exp.mpr (by change C+W+(W/2+1/4)≤1+C+2*W;linarith only [hW])

theorem exterior_clock_energy_price_exp (N : ℕ) {S W R : ℝ} (hS : 1≤S)
    (hNS : (N:ℝ)≤S) (hW : 0≤W) (hR : 0≤R) (hWR : W≤R*S) :
    exteriorClockWordEnergyPrice N W≤Real.exp (exteriorClockEnergyExponent R*S^2) := by
  let A := |(2*Real.pi*gaussianNormalization)⁻¹|
  let C := exteriorClockCapExponent
  have hC : 0≤C := by unfold C exteriorClockCapExponent exteriorClockProposalScale;positivity
  have hA : 0≤A := abs_nonneg _
  have hn : 0≤(N:ℝ) := Nat.cast_nonneg _
  have hS₀ : 0≤S := zero_le_one.trans hS
  have hSS : S≤S^2 := by nlinarith only [mul_nonneg hS₀ (sub_nonneg.mpr hS)]
  have hN2 : (N:ℝ)≤S^2 := hNS.trans hSS
  have hW2 : W≤R*S^2 := hWR.trans (mul_le_mul_of_nonneg_left hSS hR)
  have hNW : (N:ℝ)*W≤R*S^2 := by
    calc
      _ ≤ S*(R*S) := mul_le_mul hNS hWR hW hS₀
      _ = _ := by ring
  have hQ : (W+1)^2 ≤ (R+1)^2*S^2 := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity) (by linarith [hWR]) 2
  have hA2 : A≤A*S^2 := le_mul_of_one_le_right hA (hS.trans hSS)
  have hCS : C*(N:ℝ)≤C*S^2 := mul_le_mul_of_nonneg_left hN2 hC
  let D := (W+1)^2/4
  have hc0 : 0≤exteriorClockEndpointCap W := zero_le_one.trans (le_max_left _ _)
  have hh : (A*(Real.sqrt (2*W)*Real.exp D))^2≤Real.exp (2*A+2*W+2*D) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    have hAs : A^2≤(Real.exp A)^2 := pow_le_pow_left₀ hA (exterior_clock_le_exp _) 2
    calc
      _ ≤ (Real.exp A)^2*(Real.exp (2*W)*(Real.exp D)^2) :=
        mul_le_mul hAs (mul_le_mul_of_nonneg_right (exterior_clock_le_exp _) (sq_nonneg _))
          (by positivity) (by positivity)
      _ = _ := by simp only [←Real.exp_nat_mul, Nat.cast_ofNat,←Real.exp_add];congr 1;ring
  calc
    exteriorClockWordEnergyPrice N W ≤ ((Real.exp (C+2*W))^(2*N))*Real.exp (N:ℝ)*
        Real.exp (2*A+2*W+2*D) :=
      mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ hc0 (exterior_clock_cap_exp hW) _) (exterior_clock_le_exp _) (by positivity) (by positivity))
        hh (by positivity) (by positivity)
    _ = Real.exp (2*(N:ℝ)*(C+2*W)+(N:ℝ)+2*A+2*W+(W+1)^2/2) := by
      rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
      push_cast
      congr 1
      unfold D
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      change 2*(N:ℝ)*(C+2*W)+(N:ℝ)+2*A+2*W+(W+1)^2/2 ≤
        (2*C+6*R+1+2*A+(R+1)^2/2)*S^2
      nlinarith only [hCS,hNW,hN2,hA2,hW2,hQ]

theorem exterior_clock_full_energy_price (N : ℕ) (K g t : ℝ) {ζ E : ℝ}
    (hζ : 0<ζ) (hζ₁ : ζ≤1) (hE : 0≤E) :
    (4:ℝ)^N*Real.sqrt ((exteriorClockStripConstant t)^2 *
      exteriorClockWordEnergyPrice N (exteriorClockTunedW N K g ζ)*E/(2*exteriorClockTunedw N K g ζ))≤
    Real.exp (exteriorClockLocalExponent K g * (exteriorClockSize N ζ)^2+2*Real.pi* |t|)*Real.sqrt E := by
  let R := exteriorClockLinearW K g
  let S := exteriorClockSize N ζ
  let w := exteriorClockTunedw N K g ζ
  let W := exteriorClockTunedW N K g ζ
  let d := exteriorClockEnergyExponent R
  let a := exteriorClockInverseExponent K g
  let M := exteriorClockStripConstant t
  let p := exteriorClockWordEnergyPrice N W
  let c := Real.log 4+2*Real.pi+(2*Real.pi)^2
  have hW := (exterior_clockTunedW_cutoff N K g hζ hζ₁).1
  have hw := (exterior_clockTunedw_bounds N K g hζ hζ₁).1
  obtain ⟨hS,hNS,hzL⟩ := exterior_clockSize_props N hζ hζ₁
  have hS₀ : 0≤S := zero_le_one.trans hS
  have hS₂ : S≤S^2 := by nlinarith only [mul_nonneg hS₀ (sub_nonneg.mpr hS)]
  have hL : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  have hR : 0≤R := by
    unfold R exteriorClockLinearW
    have := Real.log_nonneg (le_max_left 1 (exteriorClockTailConstant K g))
    have := exteriorProposalRadius_pos K g
    positivity
  have ha : 0≤a := by unfold a exteriorClockInverseExponent; positivity
  have hc : 0≤c := by unfold c; positivity
  have hM : 0≤M := by unfold M exteriorClockStripConstant; positivity
  have hp : 0≤p := exterior_clockWordEnergyPrice_nonneg N W
  have h₁ : p ≤ Real.exp (d*S^2) :=
    exterior_clock_energy_price_exp N hS hNS hW hR (exterior_clockTunedW_linear N K g hζ hζ₁)
  have h₂ : (2*w)⁻¹≤Real.exp (a*S^2) := by
    calc
      _ ≤ w⁻¹ := inv_anti₀ hw (by linarith only [hw])
      _ ≤ Real.exp (a*S) := exterior_clock_inverse_window N K g hζ hζ₁
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS₂ ha)
  have h₃ : (4:ℝ)^N≤Real.exp (Real.log 4*S^2) := by
    rw [show (4:ℝ)^N=Real.exp ((N:ℝ)*Real.log 4) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<4)]]
    apply Real.exp_le_exp.mpr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hNS.trans hS₂) hL
  have h₄ : p*(2*w)⁻¹≤Real.exp ((d+a)*S^2) := by
    rw [add_mul,Real.exp_add]
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
  change (4:ℝ)^N*Real.sqrt (M^2*p*E/(2*w)) ≤ _
  rw [show M^2*p*E/(2*w) = M^2*((p*(2*w)⁻¹)*E) by ring,
    Real.sqrt_mul (sq_nonneg M),Real.sqrt_sq hM,
    Real.sqrt_mul (mul_nonneg hp (by positivity))]
  have h5 : Real.sqrt (p*(2*w)⁻¹)≤Real.exp (((d+a)*S^2)/2) := by
    have hZ : (Real.exp (((d+a)*S^2)/2))^2 = Real.exp ((d+a)*S^2) := by
      rw [←Real.exp_nat_mul]
      push_cast
      congr 1
      ring
    have h := Real.sqrt_le_sqrt h₄
    rwa [←hZ,Real.sqrt_sq (Real.exp_nonneg _)] at h
  calc
    _ ≤ Real.exp (Real.log 4*S^2)*M*(Real.exp (((d+a)*S^2)/2)*Real.sqrt E) := by
      rw [mul_assoc (Real.exp _) M]
      exact mul_le_mul h₃ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)) hM)
        (by positivity) (by positivity)
    _ = Real.exp ((Real.log 4+c+(d+a)/2)*S^2+2*Real.pi* |t| - c*(S^2-1))*Real.sqrt E := by
      rw [show M=Real.exp (c+2*Real.pi* |t|) from exterior_clockStripConstant_exp t,
        show (Real.log 4+c+(d+a)/2)*S^2+2*Real.pi* |t| - c*(S^2-1) =
          Real.log 4*S^2+(c+2*Real.pi* |t|)+((d+a)*S^2)/2 by ring,
        Real.exp_add (Real.log 4*S^2+(c+2*Real.pi*|t|)) (((d+a)*S^2)/2),
        Real.exp_add (Real.log 4*S^2) (c+2*Real.pi*|t|)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by
        change (Real.log 4+c+(d+a)/2)*S^2+2*Real.pi* |t| - c*(S^2-1) ≤
          (Real.log 4+c+(d+a)/2)*S^2+2*Real.pi* |t|
        exact sub_le_self _ (mul_nonneg hc (by nlinarith only [hS,hS₂]))))
      (Real.sqrt_nonneg _)

theorem exterior_tfim_local_modular_mismatch (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g t : ℝ)
    (r : FaithfulDensityMatrix (SpinConfig (Site L))) (X : SpinCutMatrix (Site L))
    (hX : X∈spinCutAlgebra (B:Set _)) (hXn : ‖X‖≤1)
    {ζ : ℝ} (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    let Q := hamiltonian L b K g
    let p := exteriorTFIMRegionalProposal L B
    cutHSNorm (exteriorMismatchLinear Q r t X) ≤
      ζ+Real.exp (exteriorClockLocalExponent K g * (exteriorClockSize B.card ζ)^2+2*Real.pi* |t|)*
        Real.sqrt (gaussianParentForm Q p (CFC.sqrt r.matrix)) := by
  intro Q p
  obtain ⟨hw,hw₁⟩ := exterior_clockTunedw_bounds B.card K g hζ hζ₁
  have hW := (exterior_clockTunedW_cutoff B.card K g hζ hζ₁).1
  have H := exterior_tfim_all_local_clock L B b K g t r X hX hXn hW hw hw₁
  refine H.trans ?_
  simp only [mul_add]
  exact add_le_add (exterior_clockTuned_error B.card K g hζ hζ₁)
    (exterior_clock_full_energy_price B.card K g t hζ hζ₁ (gaussianParentForm_nonneg ..))

end TFIMCKG
