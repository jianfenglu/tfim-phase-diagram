module
public import TFIMCKG.OrderedIntermediateFaces
public import TFIMCKG.OrderedAnnulusMeshEquilibriumSupplier

/-! All stopped exploration, seam insertion, and final failure estimates are at the target coupling. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval
set_option maxHeartbeats 1000000

theorem orderedAnnulus_physical_all_radii_from_intermediate    (r : ℕ) (K g u v m : ℝ) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<g)
    (hm : 0<m)
    (hmag : ∀ n h : ℕ, ∀ k ∈ Set.Icc u v, ∀ x (i : ℕ), i≤h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i))
    (hI : (∫ t in (0:ℝ)..v, orderedCanonicalLineResponse r v g t) ≤ (2*m^2*(v-u))/8) :
    ∃ A : ℕ, ∃ c C : ℝ, 1≤A ∧ 0<c ∧ 0<C ∧
      ∀ D : ℝ, 0<D → ∃ w : ℕ, 0<w ∧ ∀ᶠ n : ℕ in atTop,
      let B := (A+1)*n
      let N := orderedAnnulusRounds n w
      let a := orderedAnnulusWindowSize D n
      ∀ᶠ M : ℕ in atTop, ∀ (G : Type) [Fintype G]
        (sW dW : G → OVS B M) (JW : G → ℝ), (∀ f,0<JW f) →
        orderedFKWireSliceAverage (Sum.elim (orderedAnnulusSquareS B M) sW)
          (Sum.elim (orderedAnnulusSquareD B M) dW) (Sum.elim (orderedAnnulusSquareK B M K g) JW)
          (fun q => if orderedAnnulusSquareFail B M n q then 1 else 0) ≤
        (N:ℝ)*(8*(n:ℝ))*C*Real.exp (-c*(a:ℝ))+
          Real.exp (-((1/(8*(w:ℝ)))*Real.sqrt (n:ℝ)))*(((2*(2*B+2*B+2):ℕ):ℝ)*(1+2*g)) := by
  obtain ⟨A,c,C,hA,hc,hC,hBill⟩ :=
    orderedAnnulus_wire_bad_face_stage_from_intermediate r K g u v m hu huv hvK hg hm hmag hI
  refine ⟨A,c,C,hA,hc,hC,?_⟩
  intro D hD
  let ζ := 1/(24*D)
  have hζ : 0<ζ := by unfold ζ; positivity
  have hRate : 3*ζ*D≤1/8 := by
    unfold ζ
    have h : (24*D:ℝ)≠0 := by positivity
    field_simp
    nlinarith
  obtain ⟨refV⟩ := orderedAnnulus_reference_from_collared r v g u m ζ hu huv hg hm hζ hmag hI
  obtain ⟨ref⟩ := orderedAnnulusReferenceFromFaces.of_lower_coupling refV (hu.trans huv.le) hvK hg
  let w := ref.width
  have hw : 0<w := (Nat.zero_le 1).trans_lt ref.width_pos
  refine ⟨w,hw,?_⟩
  let d := ref.pad+ref.step+ref.n
  let b := min 1 (orderedAnnulusJoinPrefactor K g ζ w ref.pad ref.step (ref.depth+ref.y.val))
  let H := w+d+2
  let c₁ := b*Real.exp (-7*ζ)
  let c₂ := Real.exp (-2*K)
  let c₃ := (1-Real.exp (-1))*min (b*Real.exp (-7*ζ)/(24*(8*D+1+H))) 1
  filter_upwards [orderedAnnulus_wire_scale_eventually D hD w d ref.pad c₁ c₂ c₃] with n hScale
  dsimp only
  let B := (A+1)*n
  let a := orderedAnnulusWindowSize D n
  let N := orderedAnnulusRounds n w
  let j := orderedAnnulusStageRadius n w
  let η := (N:ℝ)*(8*(n:ℝ))*C*Real.exp (-c*(a:ℝ))
  have hBn : n≤B := by
    simpa only [one_mul] using Nat.mul_le_mul_right n (by omega : 1≤A+1)
  let hB : ∀ i, j i≤B := fun i => (orderedAnnulusStageRadius_le_n n w i).trans hBn
  obtain ⟨ha,hn,hRoom,h₁,h₂,h₃⟩ := hScale
  have hRad := orderedAnnulus_schedule_bounds n w hw hn
  have hFit (i : ℕ) (hi : i<N) : j i<n ∧ a≤n-j i := by
    have h := hRad.2.2.2.2 i hi
    have haN : 20*a≤n := by omega
    have hSep : n≤10*(n-j i) := h.2.1
    exact ⟨h.1,by omega⟩
  have hFaces := hBill B n N a j hB le_rfl hFit ha
  exact orderedAnnulus_wire_all_radii_fixed_scale B n hBn K g ζ D η
    ((hu.trans_lt huv).trans_le hvK) hg hζ.le hD.le hRate ref ha hn hRoom h₁ h₂ h₃ hFaces

theorem orderedAnnulus_mesh_uniform_polynomial_from_intermediate    (r : ℕ) (K g u v m : ℝ) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<g) (hm : 0<m)
    (hmag : ∀ n h : ℕ,∀ k∈Set.Icc u v,∀ x (i : ℕ),i≤h+1 →
      m<rectPinMean n h k g (rectPinColumn n h x i))
    (hI : (∫ t in (0:ℝ)..v,orderedCanonicalLineResponse r v g t)≤(2*m^2*(v-u))/8) :
    ∃ A : ℕ,1≤A ∧ ∀ p : ℕ,∃ C₀ : ℝ,0<C₀ ∧ ∀ᶠ n : ℕ in atTop,
      let B := (A+1)*n
      ∀ᶠ M : ℕ in atTop,OrderedUniformWireUpper (orderedAnnulusSquareS B M)
        (orderedAnnulusSquareD B M) (orderedAnnulusSquareK B M K g)
        (orderedAnnulusSquareFailureIndicator B M n) (C₀/(n:ℝ)^p) := by
  obtain ⟨A,c,C,hA,hc,hC,hSupplier⟩ :=
    orderedAnnulus_physical_all_radii_from_intermediate r K g u v m hu huv hvK hg hm hmag hI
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
