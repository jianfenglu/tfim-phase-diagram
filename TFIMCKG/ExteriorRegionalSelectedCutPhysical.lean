module
public import TFIMCKG.ExteriorRegionalSelectedCutClock
public import TFIMCKG.ExteriorRegionalCutTransferThin

/-! Select the literal cut for one late clock (the full ball or its
half-ball). The volume and the cut entropy bound are simultaneous,
with constants on an entire compact physical parameter path. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
universe uA
variable {a : Type uA} [Fintype a] [DecidableEq a] [Nonempty a]

set_option maxHeartbeats 1600000 in
theorem exterior_regional_selected_physical_cut (M k : ℝ) (hM : 0≤M) (hk : 0≤k) (Nextra : ℕ) :
    ∃ N : ℕ, ∃ w : ℕ→ℕ,
      (∀ R,Nextra*(1+R)^4+2≤w R ∧ w R≤N*(1+R)^4) ∧ ∀ (K g : ℝ),max |K| |g|≤M →
        exteriorVarFinalConstant K g≤k →
      ∀ (L : ℕ) (b : Boundary) (x : Site L) (R s : ℕ),1≤R → s≤R →
      let D := spinLightConeBall b x (R+w R)
      let W := spinLightConeBall b x s
      let T := spinLightConeBall b x R
      ∃ hW : W⊆D, T⊆D ∧ spinLightConeBall b x (s+1)⊆D ∧
        (D.card:ℝ)≤(((3+2*N)^2:ℕ):ℝ)*(1+(R:ℝ))^8 ∧
      ∀ {a : Type uA} [Fintype a] [DecidableEq a] [Nonempty a],
      ∀ (ρ τ : FaithfulDensityMatrix (SpinConfig D×a)),compressedMomentsMatch D W ρ τ →
        let Q := physicalIdleEmbedding (m:=a) (regionalCompressedHamiltonian b K g D)
        let hQ := physicalEmbedding_hermitian (physicalIdleEmbedding (m:=a))
          (regionalCompressedHamiltonian_hermitian b K g D)
        let p (i : W×Fin 3) := physicalIdleEmbedding (m:=a)
          (regionalCompressedPauli D i.1.1 (hW i.1.2) i.2)
        umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ)≤
          Real.exp (-(R:ℝ))+Real.exp ((4*k)*(1+(W.card:ℝ)+(R:ℝ))^2)*
            Real.sqrt (gaussianParentForm Q p (CFC.sqrt ρ.matrix)) := by
  obtain ⟨C,c,hC,hc,hCut⟩ := exterior_regional_physical_cut_at_accuracy_thin.{uA} M hM
  obtain ⟨N,hN⟩ := exterior_regional_selected_cut_radius_upper C c k hC hc hk
  let r (R : ℕ) := exteriorRegionalSelectedRadius C c k R
  let w (R : ℕ) := r R+1+Nextra*(1+R)^4+1
  have hUpper (R : ℕ) : w R≤(N+Nextra+1)*(1+R)^4 := by
    have h₁ : 1≤(1+R)^4 := one_le_pow₀ (by omega)
    unfold w
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add_right (hN R) _) h₁
  refine ⟨N+Nextra+1,w,fun R=>⟨by unfold w;omega,hUpper R⟩,?_⟩
  intro K g hKg hVar L b x R s hR hs D W T
  have hw : 1≤w R := by unfold w; omega
  have hW : W⊆D := regional_ball_mono b x (by omega)
  have hT : T⊆D := regional_ball_mono b x (by omega)
  have hS : spinLightConeBall b x (s+1)⊆D := regional_ball_mono b x (by omega)
  have hSize : (D.card:ℝ)≤(((3+2*(N+Nextra+1))^2:ℕ):ℝ)*(1+(R:ℝ))^8 := by
    have hh := regional_cut_ball_volume b x R (w R) (N+Nextra+1) (hUpper R)
    exact_mod_cast hh
  refine ⟨hW,hT,hS,hSize,?_⟩
  intro a _ _ _ ρ τ hMom Q hQ p
  let η := Real.exp (-(R:ℝ))
  let B := exteriorClockSize W.card (η/2)
  let Δ := (W.card:ℝ)*C*Real.exp (-c*(r R:ℝ))
  have hmr : (W.card:ℝ)≤4*(1+(R:ℝ))^2 := by
    have hm : (W.card:ℝ)≤(2*(s:ℝ)+1)^2 := by exact_mod_cast card_spinLightConeBall_le_square b x s
    have hsr : (s:ℝ)≤(R:ℝ) := by exact_mod_cast hs
    have hh : 2*(s:ℝ)+1≤2*(1+(R:ℝ)) := by linarith only [hsr]
    exact hm.trans ((pow_le_pow_left₀ (by positivity) hh 2).trans_eq (by ring))
  obtain ⟨hr,hη,hη₁,hSmall,hCoeff⟩ :=
    exterior_regional_selected_cut_clock C c k (W.card:ℝ) hC hc hk (by positivity) R hR hmr
  have hP : ∀ y∈W,spinLightConeBall b y (r R+1)⊆D := by
    intro y hy
    have hh := exterior_tfim_ball_contained_collar b x y s (R+w R) (by omega) hy
    exact (regional_ball_mono b y (show r R+1≤(R+w R)-s-1+1 by unfold w;omega)).trans hh
  have he : Real.exp (exteriorVarFinalConstant K g*B^2)≤Real.exp (k*B^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hVar (sq_nonneg _))
  have hSmall' : Real.exp (exteriorVarFinalConstant K g*B^2)*Real.sqrt Δ≤η/2 :=
    (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)).trans hSmall
  have hh := hCut K g hKg L b x s (r R) hr D hW hS hP ρ τ hMom η hη hη₁ hSmall'
  apply hh.trans
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right (he.trans hCoeff) (Real.sqrt_nonneg _)

end TFIMCKG
