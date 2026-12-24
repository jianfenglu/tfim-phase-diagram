module
public import TFIMCKG.ExteriorTiltedCubicUniformActive
public import TFIMCKG.DisorderedManuscriptThermalClock

/-! Literal Proposition 6.4 for the verified cubic transport, subject
only to the manuscript's previously named physical BG/DSS suppliers.
This is a statement about actual transported number projections, not
yet the disordered gap or entropy theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter Asymptotics
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 3000000 in
theorem exterior_tilted_cubic_prop64_with_LR
    (K g C ξ : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS) :
    ∃ (k P β CL α : ℝ) (m Rlim : ℕ),0≤k ∧ 0≤P ∧ 0<β ∧ 0≤CL ∧ 0<α ∧ 0<m ∧
    ∀ (L : ℕ) (b : Boundary),
      let Q u := hamiltonian L b (disorderedManuscriptK K u) (disorderedManuscriptG g u)
      let hQ u := hamiltonian_isHermitian L b (disorderedManuscriptK K u) (disorderedManuscriptG g u)
      let Ω u := gaussianVectorizeEquiv _ (gibbsSqrt (Q u) (hQ u))
      let Tx := exteriorTiltCubicTx (L:=L) (b:=b) K g k 2 m
      ∃ U : ℝ→ExteriorLROp (Site L),U 0=1 ∧
        (∀u∈Icc (0:ℝ) 1,HasDerivWithinAt U ((∑q,Tx q u)*U u) (Icc (0:ℝ) 1) u ∧
          star (U u)*U u=1 ∧ U u*star (U u)=1 ∧ U u (Ω 0)=Ω u) ∧
        exteriorLRBothOrientations L b U CL α ∧
        ∀ (i : Site L) (τ : ℝ),τ∈Icc (0:ℝ) 1 → ∀ R≥Rlim,
        ∀ F : ExteriorTiltPhysicalField b i R,
        ‖(U τ*exteriorTiltVacuumComplement i*star (U τ))
          (gaussianVectorizeEquiv _ (gibbsSqrt (Q τ+F.val) ((hQ τ).add F.property.1)))‖≤
          P*Real.exp (-β*Real.sqrt (Real.sqrt (R:ℝ))) := by
  obtain ⟨k,hk,hHeat⟩ := disorderedManuscript_heatCeiling K g
  obtain ⟨m,hm,hmK,hmg,B,a,CL,α,TxM,cₜ,Aₜ,hB,ha,hCL,hα,hMtx,hcₜ,hAt,hPath⟩ :=
    exterior_tilted_cubic_transport_path K g k C ξ hK hg hk hC hξ hBG hDSS hHeat
  obtain ⟨A₀,β₀,P₀,P₁,P₂,β₂,hA₀,hβ₀,hP₀,hP₁,hP₂,hβ₂,hPay,R₁,hActive⟩ :=
    exterior_tilted_cubic_uniform_active K g k B a CL α TxM cₜ Aₜ hK hg.le hk hB ha hCL hα hMtx hcₜ hAt
      m hm hmK hmg hHeat
  let Cₜ := exteriorTiltCubicTailConstant cₜ hcₜ
  have hCt : 0≤Cₜ := exterior_tilt_cubic_tail_constant_nonneg cₜ hcₜ
  let M := max K g
  have hM : 0≤M := hK.trans (le_max_left ..)
  let δ := min (β₂/2) (cₜ/(2*Real.sqrt (Real.sqrt 4)))
  have hδ : 0<δ := by unfold δ; positivity
  let Cgr := (m:ℝ)*(40*P₀+86400*P₁*M)+1
  have hCgr : 0<Cgr := by unfold Cgr; positivity
  have hgrowth := exterior_tilt_planar_gronwall_absorbs (A₀^4+1) Cgr (δ/2) (1/4)
    (by positivity) hCgr (by positivity) (by norm_num)
  obtain ⟨G,hG⟩ := eventually_atTop.1 hgrowth
  obtain ⟨Ppoly,hPpoly,hPoly⟩ := transport_stretched_to_power (β₂/2) (1/4)
    (by positivity) (by norm_num) 2
  let P := Cₜ*(m:ℝ)*Aₜ+20*(m:ℝ)*P₂*Ppoly
  let Rlim := max (max 2 R₁) ⌈max G (Real.exp 1)⌉₊
  refine ⟨k,P,δ/2,CL,α,m,Rlim,hk,by unfold P; positivity,by positivity,hCL,hα,hm,?_⟩
  intro L b Q hQ Ω Tx
  obtain ⟨hLP,hTx,hTxN,U,hU0,hU,hLR,hComm⟩ := hPath L b
  refine ⟨U,hU0,hU,hLR,?_⟩
  intro i τ hτ R hR F
  have hR₂ : 2≤R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hR₁ : R₁≤R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hRG : max G (Real.exp 1)≤(R:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right (max 2 R₁) ⌈max G (Real.exp 1)⌉₊).trans hR)
  let ℓ := exteriorTiltLogRadius A₀ (R:ℝ)
  let W := 2*(ℓ+1)
  let h := τ/(exteriorTiltSlabCount R W:ℝ)
  let v := (10*(2*(ℓ+1)+1)^2:ℕ)*((3*M)*h)
  let A := P₀*Real.exp (-β₀*Real.sqrt (Real.sqrt (ℓ:ℝ)))
  let E := P₁*v
  let z := Real.sqrt (Real.sqrt (R:ℝ))
  let N := P₂*Real.exp (-β₂*z)
  obtain ⟨hGeometry,hStep⟩ := hActive R hR₁
  have hh : 0≤h := div_nonneg hτ.1 (Nat.cast_nonneg _)
  have hE : 0≤E := by unfold E v; positivity
  have hMesh := exterior_tilted_cubic_physical_mesh b i R ℓ 2 m hm hGeometry K g k τ A E N hτ
    (by unfold A; positivity) hE (by unfold N; positivity)
    U hU0 (fun u hu=>(hU u hu).1) hTx cₜ Aₜ hcₜ hAt
    (fun j q u hu=>hComm i (j,q) u hu)
    (hStep τ hτ L b i U hLR (fun u hu=>(hU u hu).2.1) hLP hTxN (fun q u hu=>hComm i q u hu)) F
  have hRpos : (0:ℝ)<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have hR' : 1≤(R:ℝ) := by exact_mod_cast (show 1≤R by omega)
  have hTail := exterior_tilt_log_radius_tail A₀ β₀ (R:ℝ) hA₀.le hβ₀.le hR' hPay
  have hRates := exterior_tilt_cubic_mesh_rates R R ℓ le_rfl hGeometry τ M P₀ P₁ β₀ hτ.1 hτ.2
    hM hP₀ hP₁ hβ₀.le hTail
  let p := (m:ℝ)*(20*(R:ℝ)*((R:ℝ)+1)*A+20*((ℓ:ℝ)+1)*((R:ℝ)+1)*E)
  have hp : 0≤p := by unfold p A; positivity
  have hp' : τ*p≤Cgr*(1+(1+(ℓ:ℝ))^4) := by
    calc
      _ ≤ p := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ.2 hp
      _ ≤ (m:ℝ)*(40*P₀+86400*P₁*M*((ℓ:ℝ)+1)^4) :=
        mul_le_mul_of_nonneg_left hRates (Nat.cast_nonneg _)
      _ ≤ _ := by
        unfold Cgr
        have h := pow_nonneg (show 0≤1+(ℓ:ℝ) by positivity) 4
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m)
          (mul_nonneg (show 0≤40*P₀ by positivity) h),
          mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (show 0≤86400*P₁*M by positivity),h]
  have hroot : z=(R:ℝ)^(1/4:ℝ) := by
    unfold z
    simp only [Real.sqrt_eq_rpow,←Real.rpow_mul hRpos.le]
    norm_num
  have hg' : τ*p≤(δ/2)*z := by
    rw [hroot]
    exact hp'.trans (hG (R:ℝ) ((le_max_left _ _).trans hRG) (ℓ:ℝ) (Nat.cast_nonneg _)
      (exterior_tilt_log_radius_upper A₀ (R:ℝ) ((le_max_right _ _).trans hRG)))
  let g := Cₜ*(m:ℝ)*Aₜ*Real.exp (-(cₜ/2)*Real.sqrt (Real.sqrt ((R/2:ℕ):ℝ)))+
          (m:ℝ)*20*(R:ℝ)*((R:ℝ)+1)*N
  have hg₀ : 0≤g := by unfold g N; positivity
  have hg'₀ : g≤P*Real.exp (-δ*z) := by
    have hPart : Real.exp (-(cₜ/2)*Real.sqrt (Real.sqrt ((R/2:ℕ):ℝ)))≤Real.exp (-δ*z) := by
      apply Real.exp_le_exp.mpr
      have hd : (R:ℝ)/4≤((R/2:ℕ):ℝ) := by
        apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
        exact_mod_cast (show R≤(R/2)*4 by omega)
      have hh := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hd)
      rw [Real.sqrt_div hRpos.le,Real.sqrt_div (Real.sqrt_nonneg _)] at hh
      have h₁ := mul_le_mul_of_nonneg_left hh (show 0≤cₜ/2 by positivity)
      have h₂ := mul_le_mul_of_nonneg_right
        (min_le_right (β₂/2) (cₜ/(2*Real.sqrt (Real.sqrt 4)))) (Real.sqrt_nonneg (Real.sqrt (R:ℝ)))
      unfold δ z
      linarith only [h₁,h₂,show cₜ/2*(Real.sqrt (Real.sqrt (R:ℝ))/Real.sqrt (Real.sqrt 4))=
        cₜ/(2*Real.sqrt (Real.sqrt 4))*Real.sqrt (Real.sqrt (R:ℝ)) by ring]
    have hPoly' : (R:ℝ)*((R:ℝ)+1)*Real.exp (-(β₂/2)*z)≤Ppoly := by
      have h := hPoly R
      rw [←hroot] at h
      calc
        _ ≤ (1+(R:ℝ))^2*(Ppoly/(1+(R:ℝ))^2) := by
          apply mul_le_mul _ h (Real.exp_pos _).le (by positivity)
          nlinarith only [hRpos.le]
        _ = _ := by field_simp
    have hN' : (m:ℝ)*20*(R:ℝ)*((R:ℝ)+1)*N≤20*(m:ℝ)*P₂*Ppoly*Real.exp (-δ*z) := by
      unfold N
      have he : Real.exp (-β₂*z)=Real.exp (-(β₂/2)*z)*Real.exp (-(β₂/2)*z) := by
        rw [←Real.exp_add]
        congr 1
        ring
      rw [he]
      calc
        _ = (20*(m:ℝ)*P₂)*((R:ℝ)*((R:ℝ)+1)*Real.exp (-(β₂/2)*z))*
          Real.exp (-(β₂/2)*z) := by ring
        _ ≤ _ := by
          have he' : Real.exp (-(β₂/2)*z)≤Real.exp (-δ*z) := by
            apply Real.exp_le_exp.mpr
            have hh := mul_le_mul_of_nonneg_right
              (min_le_left (β₂/2) (cₜ/(2*Real.sqrt (Real.sqrt 4)))) (show 0≤z by positivity)
            change δ*z≤(β₂/2)*z at hh
            linarith only [hh]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hPoly' (by positivity)) he' (Real.exp_pos _).le (by positivity)
    unfold g
    calc
      _ ≤ Cₜ*(m:ℝ)*Aₜ*Real.exp (-δ*z)+20*(m:ℝ)*P₂*Ppoly*Real.exp (-δ*z) :=
        add_le_add (mul_le_mul_of_nonneg_left hPart (by positivity)) hN'
      _ = _ := by unfold P; ring
  apply hMesh.trans
  calc
    _ ≤ (P*Real.exp (-δ*z))*Real.exp ((δ/2)*z) := by
      apply mul_le_mul _ (Real.exp_le_exp.mpr hg') (Real.exp_pos _).le (by positivity)
      exact ((by simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ.2 hg₀ : τ*g≤g)).trans hg'₀
    _ = _ := by rw [mul_assoc,←Real.exp_add]; congr 2; ring

end TFIMCKG
