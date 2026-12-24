module
public import TFIMCKG.DisorderedLPPLParameters
public import TFIMCKG.DisorderedLPPLGeometry
public import TFIMCKG.DisorderedSafeMeshAssembly
public import TFIMCKG.DisorderedObservationMarginal
/-! Apply the two named equilibrium inputs on the actual free or no-wrap
periodic balls. Global constants are independent of volume and exterior
perturbation norm; the finite-mesh threshold itself need not be. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical Topology Matrix Matrix.Norms.L2Operator

theorem disorderedPeriodicDistance_le_side {N : ℕ} (x y : Site N) :
    disorderedLatticeDistance .periodic x y≤N := by
  have hc (u v : Fin N) : 2*disorderedCoordinateDistance .periodic u v≤N := by
    change 2*min (Nat.dist u.val v.val) (N-Nat.dist u.val v.val)≤N
    have h₁ := min_le_left (Nat.dist u.val v.val) (N-Nat.dist u.val v.val)
    have h₂ := min_le_right (Nat.dist u.val v.val) (N-Nat.dist u.val v.val)
    have h₃ : Nat.dist u.val v.val≤N := by
      unfold Nat.dist
      have hu := u.isLt
      have hv := v.isLt
      omega
    omega
  unfold disorderedLatticeDistance
  have h₁ := hc x.1 y.1
  have h₂ := hc x.2 y.2
  omega

theorem disorderedLPPL_openChart {N : ℕ} (bnd : Boundary) (x : Site N) (s r : ℕ)
    (hr : 15≤r) (hs : s≤r/3+1)
    (hN : bnd = .periodic → r ≤ N) :
    Nonempty (DisorderedOpenBallChart bnd x s) := by
  cases bnd
  · exact ⟨disorderedOpenFreeChart x s⟩
  · let : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt x.1.isLt)⟩
    have h := hN rfl
    exact ⟨disorderedOpenPeriodicChart x s (by omega)⟩

theorem disorderedLPPLStoppingCollar_card {N : ℕ} (bnd : Boundary) (U : Finset (Site N))
    (a : Site N) (r : ℕ) (hr : 15≤r) (hN : bnd = .periodic → r ≤ N) :
    ((disorderedStoppingBallCollar bnd U a r).card:ℝ)≤4*(r:ℝ) := by
  let W := disorderedStoppingBallCollar bnd U a r
  obtain ⟨c⟩ := disorderedLPPL_openChart bnd a (r/3+1) r hr le_rfl hN
  have hb : (W.image Subtype.val).card≤4*(r/3+1) := by
    apply disorderedActiveOuterCollar_card bnd a (r/3) _ _ c
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hx).2
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hb
  have hh : W.card≤4*r := hb.trans (by omega)
  exact_mod_cast hh

set_option maxHeartbeats 1000000 in
theorem disorderedPhysicalLPPL_largeRadius {N : ℕ}
    (bnd : Boundary) (U : Finset (Site N)) (P : Finset U) (a₀ : U)
    (D k₀ E₀ A₀ r : ℕ) (hr : 15≤r) (hRootRad : 12*(D+1)≤r)
    (hAnchor : a₀.1∈disorderedObservationSites U P)
    (hDiam : ∀ a∈disorderedObservationSites U P,disorderedLatticeDistance bnd a₀.1 a≤D)
    (hFar : ∀ a∈disorderedObservationSites U P,∀ c∉U,r≤disorderedLatticeDistance bnd a c)
    (hExterior : ∃ c : Site N,c∉U)
    (hk : (disorderedObservationTrueCollar bnd U P).card≤k₀)
    (hE : (disorderedTouchedBonds bnd (disorderedObservationSites U P)).card≤E₀)
    (hA : Fintype.card (SpinOutside P)≤A₀)
    (K g C ξ : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS)
    (q : DisorderedLPPLParameters K g C ξ k₀) (hScale : q.L+1≤r/3+1)
    (V₁ V₂ : SpinCutMatrix (SpinOutside U)) (hv₁ : V₁.IsHermitian) (hv₂ : V₂.IsHermitian)
    (h₁ : (hamiltonian N bnd K g+spinEmbedExterior U V₁).IsHermitian)
    (h₂ : (hamiltonian N bnd K g+spinEmbedExterior U V₂).IsHermitian) :
    let ρ₁ := (gibbsDensity (hamiltonian N bnd K g+spinEmbedExterior U V₁) h₁).matrix
    let ρ₂ := (gibbsDensity (hamiltonian N bnd K g+spinEmbedExterior U V₂) h₂).matrix
    matrixTraceNorm (disorderedPhysicalObservationMarginal U P (ρ₁-ρ₂))≤
      (2*Real.exp (2*(K*(E₀:ℝ))+g*(A₀:ℝ))*q.M)*Real.exp (-q.α*(r:ℝ)) := by
  intro ρ₁ ρ₂
  let dist := disorderedLatticeDistance (N:=N) bnd
  let L := q.L
  let b := disorderedLPPLBranchCap L
  let m := disorderedGridChoice L ξ
  have hm : 0<m := disorderedLPPLGridChoice_pos L ξ
  let : NeZero m := ⟨hm.ne'⟩
  let Ap := disorderedObservationTrueCollar bnd U P
  let W := disorderedStoppingBall bnd U a₀.1 r
  let Wp := disorderedStoppingBallCollar bnd U a₀.1 r
  let allowed (x : U) := dist a₀.1 x.1+(L+1)≤r/3
  have haFar := hFar a₀.1 hAnchor
  have hN (hp : bnd=.periodic) : r≤N := by
    obtain ⟨c,hc⟩ := hExterior
    have h := haFar c hc
    rw [hp] at h
    exact h.trans (disorderedPeriodicDistance_le_side a₀.1 c)
  have hSafe : ∀ x : U,allowed x→∀ z,dist x.1 z≤L+1→z∈U :=
    disorderedSafeBall_from_distance bnd U a₀.1 r L (by omega) haFar
  have hChart (x : U) (hx : allowed x) : DisorderedOpenBallChart bnd x.1 (L+1) := by
    have hs : L+1≤r/3+1 := by dsimp only [allowed] at hx; omega
    exact Classical.choice (disorderedLPPL_openChart bnd x.1 (L+1) r hr hs hN)
  have hLocal : ∀ x : U,(disorderedLocalCollar U dist x L).card≤b := by
    intro x
    obtain ⟨chart⟩ := disorderedLPPL_openChart bnd x.1 (L+1) r hr hScale hN
    let S := disorderedLocalCollar U dist x L
    have hh : (S.image Subtype.val).card≤b := by
      apply disorderedActiveOuterCollar_card bnd x.1 L _ _ chart
      intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact (disorderedLocalCollar_mem U dist x y L).1 hy
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hh
    exact hh
  have hCmps := disorderedPhysicalSafeComparison_eventually_of_static (m:=m) U L allowed
    hSafe hChart K g C ξ q.p hK hg hC hξ rfl q.hLocal hBG hDSS
  have hM := q.hM
  apply disorderedPhysicalObservationMarginal_traceNorm _ _ _ _ (by positivity)
  intro O hO
  have hBig := disorderedPhysicalLPPL_of_safeComparison bnd U P Ap
    (disorderedObservation_noAC_of_distance bnd U P r (by omega) hFar)
    (disorderedObservationTrueCollar_mem bnd U P) K g hK hg V₁ V₂ hv₁ hv₂ h₁ h₂
    dist a₀ L r (D+1) b m (by dsimp [b,disorderedLPPLBranchCap]; omega) hm
    (fun x=>disorderedLatticeDistance_self bnd x.1)
    (fun x=>disorderedEdge_distance_step bnd x.1)
    (disorderedLatticeDistance_triangle bnd) hSafe hLocal
    (disorderedObservationTrueCollar_radius bnd U P a₀.1 D hDiam)
    hRootRad W Wp (fun x hx=>(disorderedStoppingBall_mem bnd U a₀.1 r x).2 hx)
    (disorderedStoppingBall_sep bnd U a₀.1 r (by omega) haFar)
    (disorderedStoppingBall_boundary bnd U a₀.1 r)
    4 (by norm_num) (disorderedLPPLStoppingCollar_card bnd U a₀.1 r hr hN)
    q.p q.t q.z q.ε q.hp q.hp1 q.ht.le q.htz q.hGate q.hε.le hCmps O hO
  let k := (Ap.image Subtype.val).card
  let n := r/b
  let v := 2*Real.log (Real.cosh g)
  let E := (disorderedTouchedBonds bnd (disorderedObservationSites U P)).card
  let A := Fintype.card (SpinOutside P)
  let B (j : ℕ) := (j:ℝ)*(q.p*(b:ℝ))^(n/2)*(1+Real.exp (v*q.ε*(n:ℝ)))+
    q.z^j*Real.exp (-(q.ε*Real.log q.t)*(n:ℝ)*((n/2:ℕ):ℝ))*
      (1+Real.exp (v*4*(r:ℝ)))
  change ‖(disorderedNestedObservation U P O*(ρ₁-ρ₂)).trace‖ ≤
    2*Real.exp (2*(K*(E₀:ℝ))+g*(A₀:ℝ))*q.M*Real.exp (-q.α*(r:ℝ))
  have hk' : k≤k₀ := by dsimp only [k]; rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hk
  have hZ : 1≤q.z := q.ht.le.trans q.htz
  have hb : B k≤B k₀ := by
    unfold B
    have ht : (k:ℝ)≤(k₀:ℝ) := by exact_mod_cast hk'
    have hx : q.z^k≤q.z^k₀ := pow_le_pow_right₀ hZ hk'
    have hp := q.hp.le
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (pow_nonneg (mul_nonneg hp (Nat.cast_nonneg _)) _)) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity))
  have hB : 0≤B k₀ := by unfold B; have hp := q.hp.le; have hz := zero_le_one.trans hZ; positivity
  have hCost : 2*Real.exp (2*(K*(E:ℝ))+g*(A:ℝ))≤2*Real.exp (2*(K*(E₀:ℝ))+g*(A₀:ℝ)) := by
    have hE' : (E:ℝ)≤(E₀:ℝ) := by exact_mod_cast hE
    have hA' : (A:ℝ)≤(A₀:ℝ) := by exact_mod_cast hA
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE' hK) (by norm_num))
        (mul_le_mul_of_nonneg_left hA' hg.le))) (by norm_num)
  change ‖(disorderedNestedObservation U P O*(ρ₁-ρ₂)).trace‖ ≤
    2*Real.exp (2*(K*(E:ℝ))+g*(A:ℝ))*B k at hBig
  calc
    _ ≤ 2*Real.exp (2*(K*(E:ℝ))+g*(A:ℝ))*B k := hBig
    _ ≤ 2*Real.exp (2*(K*(E:ℝ))+g*(A:ℝ))*B k₀ :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 2*Real.exp (2*(K*(E₀:ℝ))+g*(A₀:ℝ))*B k₀ :=
      mul_le_mul_of_nonneg_right hCost hB
    _ ≤ _ := by
      have hMul : (0:ℝ)≤2*Real.exp (2*(K*(E₀:ℝ))+g*(A₀:ℝ)) := by positivity
      have hAbs : B k₀ ≤ q.M*Real.exp (-q.α*(r:ℝ)) := q.absorption r
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hAbs hMul

end TFIMCKG
