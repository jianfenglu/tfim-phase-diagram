module
public import TFIMCKG.RegionalColumnMoment
public import TFIMCKG.TFIMRegionalPartnerLocality

/-! Amplitude-sensitive locality moments of the actual regional transport
partner, including the regional clock and the modular dressing. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra BigOperators Kronecker

private theorem rcmBallMono {L : ℕ} (b : Boundary) (x : Site L) {m n : ℕ}
    (hmn : m≤n) : spinCutAlgebra ((spinLightConeBall b x m) : Set (Site L)) ≤ spinCutAlgebra ((spinLightConeBall b x n) : Set (Site L)) := by
  apply Algebra.adjoin_mono
  rintro _ ⟨y,hy,h⟩
  exact ⟨y,(mem_spinLightConeBall_iff_dist b x y n).mpr (((mem_spinLightConeBall_iff_dist b x y m).mp hy).trans_le hmn),h⟩

set_option maxHeartbeats 2000000 in
/-- The original C partner has polynomial moments of arbitrary order.
The source assumptions concern the *undressed* residual only. In particular
a small source norm and small error outside its core give genuinely small
moments. All constants precede volume and canonical Kraus rank. -/
theorem tfimRegional_C_moment (K g c : ℝ) (hc : 0<c) (p : ℕ) :
    ∃ θ A G₀ V₀ W : ℝ, 0<θ ∧ 0≤A ∧ 0≤G₀ ∧ 0≤V₀ ∧ 0≤W ∧
    ∀ (L : ℕ) (b : Boundary) (x : Site L) (B : Finset (Site L)) (ℓ s : ℕ), ℓ≤s →
    B⊆spinLightConeBall b x s → ∀ (t : ℝ) (ht : 0≤t), t*(B.card:ℝ)≤Real.exp (θ*(s:ℝ)) →
    ∀ (D : ℝ), 0≤D → ∀ (O : SpinCutMatrix (Site L)) (P : ℕ→SpinCutMatrix (Site L)),
    (∀ k, ℓ≤k → P k∈spinCutAlgebra ((spinLightConeBall b x k) : Set _)) →
    (∀ k, ℓ≤k → ‖O-P k‖≤D*Real.exp (-c*(k:ℝ))) →
    let U := (1/2+(5/4:ℝ)*(2*(ℓ:ℝ)+1)^2*(max |K| |g|))*(‖O‖+D*Real.exp (-c*(ℓ:ℝ))) +
      A*D*Real.exp (-(c/2)*(ℓ:ℝ))
    let G := G₀*(D+‖O‖)
    let V := G+(U+G)*V₀
    let R := entropyGibbsFourthUnit (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)
    PhysicalColumnMoment b x p (fun j=>entropyKrausConjugate R (tfimRegionalC L b K g B t ht O j))
      ((1+8*((s:ℝ)+1))^p*U+W*Real.sqrt (U*V)) := by
  obtain ⟨θ,C,hθ,_,hC,hdyn⟩ := tfimRegional_partner_column_of_source_cut K g
  obtain ⟨a,A,J,ha,hA,hJ,hsrc⟩ := tfim_dressed_source_exp_localization K g c hc
  let α := (min a θ)/4
  have hα : 0<α := div_pos (lt_min ha hθ) (by norm_num)
  obtain ⟨W,hW,hM⟩ := physical_moment_of_exp_far p α hα
  let V₀ := Real.sqrt (2*C)
  have hV₀ : 0≤V₀ := Real.sqrt_nonneg _
  refine ⟨θ,A,J*Real.exp a,V₀,W,hθ,hA,mul_nonneg hJ (Real.exp_pos _).le,hV₀,hW,?_⟩
  intro L b x B ℓ s hℓ hB t ht hclock D hD O P hP herr U G V R
  let H := hamiltonian_isHermitian L b K g
  let C' j := entropyKrausConjugate R (tfimRegionalC L b K g B t ht O j)
  obtain ⟨hU,hcut⟩ := hsrc L b x ℓ D hD O P hP herr
  have hub : ‖entropyPartnerLeftSource H O‖≤U := hU
  have hU₀ : 0≤U := (norm_nonneg _).trans hub
  have hG₀ : 0≤G := by dsimp only [G]; positivity
  have hV : 0≤V := by dsimp only [V]; positivity
  have hC' : ‖regionalKrausColumn C'‖≤U := (tfimRegional_dressedC_norm_le L b K g B t ht O).trans hub
  have h := hM L b x (8*(s+1)) C' U V hV hC'
  have hn : ((8*(s+1):ℕ):ℝ)=8*((s:ℝ)+1) := by push_cast; ring
  rw [hn] at h
  apply h
  intro r hr
  let S := spinLightConeBall b x r
  let N := r/4
  have hℓN : ℓ≤N := by dsimp only [N]; omega
  have hNr : 2*N+4≤r := by dsimp only [N]; omega
  have hs : ∀y∈B,spinLightConeBall b y (r-s)⊆S :=
    fun _ hy=>spin_anchor_contains_subball b x s r (by omega) (hB hy)
  obtain ⟨Z,hZ,hE⟩ := hcut N hℓN
  let η := J*(D+‖O‖)*Real.exp (-a*(N:ℝ))
  have hZr : Z∈spinCutAlgebra (S : Set _) := rcmBallMono b x hNr hZ
  have hη : ‖entropyPartnerLeftSource H O-Z‖≤η := hE
  have hG : η≤G*Real.exp (-α*(r:ℝ)) := by
    have hn : (r:ℝ)≤4*((N:ℝ)+1) := by exact_mod_cast (show r≤4*(N+1) by dsimp [N]; omega)
    have hh : -a*(N:ℝ) ≤ a+-α*(r:ℝ) := by
      have h₁ := mul_le_mul_of_nonneg_left hn ha.le
      have h₂ := mul_le_mul_of_nonneg_right (min_le_left a θ) (Nat.cast_nonneg (α:=ℝ) r)
      dsimp only [α]; linarith
    calc
      η ≤ J*(D+‖O‖)*(Real.exp a*Real.exp (-α*(r:ℝ))) := by
        dsimp only [η]; rw [← Real.exp_add]; gcongr
      _ = _ := by dsimp only [G]; ring
  have he : Real.exp (-α*(r:ℝ))≤1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) r])
  have hZG : ‖Z‖≤U+G := by
    have h₀ := norm_le_norm_add_norm_sub' Z (entropyPartnerLeftSource H O)
    rw [norm_sub_rev Z (entropyPartnerLeftSource H O)] at h₀
    exact h₀.trans (add_le_add hub (hη.trans (hG.trans (mul_le_of_le_one_right hG₀ he))))
  let δ := Real.sqrt (2*(t*(B.card:ℝ)*C*Real.exp (-θ*(((r-s:ℕ):ℝ)-1))))
  have hδ₀ : 0≤δ := Real.sqrt_nonneg _
  have hδ : δ≤V₀*Real.exp (-α*(r:ℝ)) := by
    apply (regional_sqrt_clock_tail hθ hC (by omega : 4*(s+1)<r) hclock).trans
    apply mul_le_mul_of_nonneg_left _ hV₀
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right (min_le_right a θ) (Nat.cast_nonneg (α:=ℝ) r)
    dsimp only [α]; linarith
  obtain ⟨E,hE'⟩ := hdyn L b B S (r-s) (by omega) hs t ht O Z η hZr hη
  let Q j := spinEmbedInterior S (E j)
  refine ⟨Q,fun j=>spinEmbedInterior_mem S (E j),?_⟩
  have hb : ‖regionalKrausColumn (fun j=>C' j-Q j)‖≤η+‖Z‖*δ := hE'
  calc
    _ = ‖regionalKrausColumn (fun j=>C' j-Q j)‖ := norm_sub_rev (regionalKrausColumn Q) (regionalKrausColumn C')
    _ ≤ _ := hb
    _ ≤ G*Real.exp (-α*(r:ℝ))+(U+G)*(V₀*Real.exp (-α*(r:ℝ))) :=
      add_le_add hG (mul_le_mul hZG hδ hδ₀ (add_nonneg hU₀ hG₀))
    _ = _ := by dsimp only [V]; ring

end TFIMCKG
