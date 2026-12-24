module
public import TFIMCKG.CriticalDarkHeatSpectralFilter
public import TFIMCKG.FieldCutThermalLogTwo

/-! A volume-free separated heat matrix-element estimate suffices for the
original sampler's square-root clustering. The factor from the polynomial
moments is paid by choosing the degree as a small multiple of distance. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped InnerProductSpace Matrix ComplexOrder

theorem critical_square_root_clustering_scalar (C v b : ℝ) (hC : 0≤C)
    (hv : 0≤v) (hb : 0<b) :
    ∃ A a : ℝ,0<A ∧ 0<a ∧ ∀ (d x s : ℝ),0≤d→0≤x→x≤1 →
      (∀ m : ℕ,s≤2*(m+1)*(7^m*(C*Real.exp (v*(m:ℝ)-b*d)))+
        2*Real.exp (-(m:ℝ)*(x/2))) →
      s≤A*Real.exp (-a*d*x) := by
  let ξ := b/(2*(v+4))
  let a := min (b/2) (ξ/2)
  have hξ : 0<ξ := div_pos hb (by positivity)
  have ha : 0<a := lt_min (half_pos hb) (half_pos hξ)
  refine ⟨2*C+2*Real.exp 1,a,by positivity,ha,?_⟩
  intro d x s hd hx hx1 h
  let m := ⌊ξ*d⌋₊
  have hml : (m:ℝ)≤ξ*d := Nat.floor_le (by positivity)
  have hmu : ξ*d < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hξeq : ξ*(v+4)=b/2 := by dsimp [ξ]; field_simp
  have hspeed : (v+4)*(m:ℝ)≤(b/2)*d := by
    have hh := mul_le_mul_of_nonneg_left hml (by positivity : 0≤v+4)
    convert hh using 1
    rw [←hξeq]
    ring
  have hxD : a*d*x≤(b/2)*d := calc
    _ ≤ a*d*1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (min_le_left ..) hd
  have hxE : a*d*x≤ξ*d*(x/2) := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show a≤ξ/2 from min_le_right ..) hd) hx
    convert hh using 1; ring
  have h7 : (7:ℝ)≤Real.exp 3 := by
    have he : (2:ℝ)≤Real.exp 1 := by
      have hh := Real.add_one_le_exp (1:ℝ)
      norm_num at hh
      exact hh
    have he3 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) he 3
    rw [show Real.exp 3=Real.exp 1^3 by simp [← Real.exp_nat_mul]]
    exact (by norm_num : (7:ℝ)≤2^3).trans he3
  have hp : (7:ℝ)^m≤Real.exp ((m:ℝ)*3) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h7 m
  have hmp : (m:ℝ)+1≤Real.exp (m:ℝ) := Real.add_one_le_exp _
  have hfirst : 2*(m+1)*(7^m*(C*Real.exp (v*(m:ℝ)-b*d)))≤2*C*Real.exp (-a*d*x) := calc
    _ = (2*C)*(((m:ℝ)+1)*(7^m*Real.exp (v*(m:ℝ)-b*d))) := by ring
    _ ≤ (2*C)*(Real.exp (m:ℝ)*(Real.exp ((m:ℝ)*3)*Real.exp (v*(m:ℝ)-b*d))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul hmp (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity) (by positivity)
    _ = (2*C)*Real.exp ((v+4)*(m:ℝ)-b*d) := by
      rw [←Real.exp_add,←Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hsecond : 2*Real.exp (-(m:ℝ)*(x/2))≤(2*Real.exp 1)*Real.exp (-a*d*x) := by
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have he := mul_le_mul_of_nonneg_right hmu.le (show 0≤x/2 by positivity)
    linarith
  exact (h m).trans ((add_le_add hfirst hsecond).trans_eq (by ring))

/-- The sole input is an operator heat reading, for positive uniform constants
and the actual finite doubled parent. Integer clocks are sufficient. -/
def TFIMSeparatedHeatMomentBound (K g : ℝ) : Prop :=
  ∃ C v b : ℝ,0≤C ∧ 0≤v ∧ 0<b ∧ ∀ (L : ℕ) (bc : Boundary) (x y : Site L) (k : ℕ),
    let Ω := tfimGaussianGibbsVector L bc K g
    let A := physicalMagneticRead x Ω
    let Y := physicalMagneticRead y Ω
    ‖inner ℂ A ((NormedSpace.exp (-tfimCriticalHeatParent L bc K g)^k) Y)-inner ℂ A Y‖≤
      C*Real.exp (v*(k:ℝ)-b*((tfimCutGraph L bc).dist y x:ℝ))

theorem tfim_square_root_clustering_of_separated_heat (K g : ℝ)
    (heat : TFIMSeparatedHeatMomentBound K g) : TFIMSquareRootClustering K g := by
  obtain ⟨C,v,b,hC,hv,hb,hheat⟩ := heat
  obtain ⟨A,a,hA,ha,h⟩ := critical_square_root_clustering_scalar C v b hC hv hb
  refine ⟨A,a,hA,ha,?_⟩
  intro L bc x y
  let d := ((tfimCutGraph L bc).dist y x:ℝ)
  let f := min (Real.sqrt (tfimGaussianKMSGap L bc K g)) 1
  apply h d f _ (Nat.cast_nonneg _) (le_min (Real.sqrt_nonneg _) zero_le_one) (min_le_right ..)
  intro m
  let D := C*Real.exp (v*(m:ℝ)-b*d)
  apply tfim_critical_born_signal_from_heat_moments L bc K g x y m D (by positivity)
  dsimp only
  intro k hk
  apply (hheat L bc x y k).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hv) _
theorem tfim_critical_three_rates_logTwo_of_separated_heat {g : ℝ} (hg : 0≤g)
    (hHeat : TFIMSeparatedHeatMomentBound (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ A : ℝ,0<A ∧ ∀ (L : ℕ) (b : Boundary),8≤L →
      let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
      let η := A*Real.log ((L:ℝ)+2)^2/(L:ℝ)^2
      tfimGaussianKMSGap L b K g≤η ∧
      (∀ α : ℝ,(∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        α*umegakiEntropy ρ σ≤gaussianEntropyProduction (hamiltonian_isHermitian L b K g)
          (pauliProposals L) ρ) → α≤2*η) ∧
      (∀ t : ℝ,0≤t → (∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
        ρ.PosSemidef → ρ.trace=1 → matrixTraceNorm
          (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ-σ.matrix)/2≤1/4) →
        Real.log 2 / η≤t) :=
  tfim_critical_three_rates_logTwo_of_clustering hg
    (tfim_square_root_clustering_of_separated_heat _ _ hHeat)

end TFIMCKG
