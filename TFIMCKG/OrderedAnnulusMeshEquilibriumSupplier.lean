module
public import TFIMCKG.OrderedAnnulusUniformCollar
public import TFIMCKG.OrderedAnnulusPolynomialBill
public import TFIMCKG.OrderedAnnulusSquareConditionalThin

/-! Extract the finite-mesh uniform exterior estimate from the
verified annulus exploration before taking a continuum limit.
No inferred uniformity from pointwise continuum convergence. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

theorem orderedAnnulus_mesh_uniform_polynomial_of_equilibrium
    (r : ℕ) (K g u m : ℝ) (hu : 0≤u) (huK : u<K) (hg : 0<g) (hm : 0<m)
    (hmag : ∀ n h : ℕ,∀ k∈Set.Icc u K,∀ x (i : ℕ),i≤h+1 →
      m<rectPinMean n h k g (rectPinColumn n h x i))
    (hI : (∫ t in (0:ℝ)..K,orderedCanonicalLineResponse r K g t)≤(2*m^2*(K-u))/8) :
    ∃ A : ℕ,1≤A ∧ ∀ p : ℕ,∃ C₀ : ℝ,0<C₀ ∧ ∀ᶠ n : ℕ in atTop,
      let B := (A+1)*n
      ∀ᶠ M : ℕ in atTop,OrderedUniformWireUpper (orderedAnnulusSquareS B M)
        (orderedAnnulusSquareD B M) (orderedAnnulusSquareK B M K g)
        (orderedAnnulusSquareFailureIndicator B M n) (C₀/(n:ℝ)^p) := by
  obtain ⟨A,c,C,hA,hc,hC,hSupplier⟩ :=
    orderedAnnulus_physical_all_radii_uniform_collar r K g u m hu huK hg hm hmag hI
  refine ⟨A,hA,?_⟩
  intro p
  let D : ℝ := ((p:ℝ)+2)/c
  have hD : 0<D := by unfold D; positivity
  obtain ⟨w,hw,hPhys⟩ := hSupplier D hD
  let k : ℝ := 1/(8*(w:ℝ))
  let C₀ := 8*C+(((2*(p+1)).factorial:ℕ):ℝ)/k^(2*(p+1))*(8*((A:ℝ)+1)+4)*(1+2*g)
  have hC₀ : 0<C₀ := by unfold C₀ k; positivity
  refine ⟨C₀,hC₀,?_⟩
  have hMul : (p:ℝ)+2≤c*D := by
    unfold D
    rw [←mul_div_assoc,mul_comm c,mul_div_cancel_right₀ _ hc.ne']
  filter_upwards [hPhys,eventually_ge_atTop (1:ℕ)] with n hMesh hn
  intro B
  have hNum := orderedAnnulus_polynomial_bill p A w n C c D g hw hn hC.le hc.le hg.le hMul
  filter_upwards [hMesh] with M hM
  intro G _ sW dW JW hJW
  exact (hM G sW dW JW hJW).trans hNum

end TFIMCKG
