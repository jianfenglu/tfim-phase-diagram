module
public import TFIMCKG.ExteriorRegionalAmplifierBounds
public import TFIMCKG.RegionalClockSmoothing
import all TFIMCKG.TraceMixing

/-! Real contraction and a complex-time bound depending on the active
cut dimension, for the original Heisenberg/Schrödinger evolutions. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {n a j : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype a] [DecidableEq a] [Nonempty a] [Fintype j]

theorem exterior_regional_amp_exp (G : Matrix n n ℂ→L[ℂ]Matrix n n ℂ) (z : ℂ) :
    exteriorHeatAmplified (a:=a) (NormedSpace.exp (z • G))=
      NormedSpace.exp (z • exteriorHeatAmplified (a:=a) G) := by
  let S := Matrix n n ℂ→L[ℂ]Matrix n n ℂ
  let T := Matrix (a×n) (a×n) ℂ→L[ℂ]Matrix (a×n) (a×n) ℂ
  let +nondep : NormedAlgebra ℚ S := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ T := .restrictScalars ℚ ℂ _
  let E : S→ₐ[ℂ]T := exteriorHeatAmplificationHom
  have h := NormedSpace.map_exp E E.toLinearMap.continuous_of_finiteDimensional (z • G)
  rw [map_smul] at h
  exact h

def exteriorRegionalIdleGenerator {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) :
    Matrix (n×a) (n×a) ℂ→L[ℂ]Matrix (n×a) (n×a) ℂ :=
  let E := physicalIdleEmbedding (n:=n) (m:=a)
  (gaussianHeisenbergLinearMap (physicalEmbedding_hermitian E hQ) (fun u=>E (p u))).toContinuousLinearMap

theorem exterior_regional_idle_halfplane {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian) (z : ℂ) (hz : 0≤z.re) :
    ‖NormedSpace.exp (z • exteriorRegionalIdleGenerator (a:=a) hQ p)‖≤
      Real.exp ((5/2)*Real.log (Fintype.card n:ℝ)+‖Q‖) := by
  let E := physicalIdleEmbedding (n:=n) (m:=a)
  let F := exteriorFirstIdleEmbedding (a:=a) (n:=n)
  let S := regionalMatrixReindex (Equiv.prodComm n a)
  let J := S.toStarAlgHom
  let hE := physicalEmbedding_hermitian E hQ
  let hF := physicalEmbedding_hermitian F hQ
  let G := exteriorRegionalIdleGenerator (a:=a) hQ p
  let H := (gaussianHeisenbergLinearMap hF (fun i=>F (p i))).toContinuousLinearMap
  have hJF (Y : Matrix n n ℂ) : J (E Y)=F Y := by
    ext ⟨v,r⟩ ⟨w,s⟩; change Y r s*(1:Matrix a a ℂ) v w=(1:Matrix a a ℂ) v w*Y r s
    exact mul_comm ..
  have hf (Y : Matrix (n×a) (n×a) ℂ) : J (G Y)=H (J Y) := by
    change J (gaussianHeisenbergLinearMap hE (fun i=>E (p i)) Y)=
      gaussianHeisenbergLinearMap hF (fun i=>F (p i)) (J Y)
    rw [gaussianHeisenbergLinearMap_apply hE _ (fun i=>physicalEmbedding_hermitian E (hp i)),
      gaussianHeisenbergLinearMap_apply hF _ (fun i=>physicalEmbedding_hermitian F (hp i)),
      physicalEmbedding_gaussianHeisenberg J S.injective hE _ (fun i=>physicalEmbedding_hermitian E (hp i))]
    have hh (U V : Matrix (a×n) (a×n) ℂ) (hU : U.IsHermitian) (hV : V.IsHermitian)
        (h : U=V) : gaussianHeisenberg hU (fun i=>F (p i)) (J Y)=
        gaussianHeisenberg hV (fun i=>F (p i)) (J Y) := by subst V; rfl
    simp only [hJF]
    exact hh _ _ _ _ (hJF Q)
  have hI (Y : Matrix (n×a) (n×a) ℂ) :
      J ((z • G) Y)=(z • H) (J Y) := by
    change J (z • G Y)=z • H (J Y); rw [map_smul,hf]
  have hExp (Y : Matrix (n×a) (n×a) ℂ) :
      J (NormedSpace.exp (z • G) Y)=NormedSpace.exp (z • H) (J Y) :=
    endExp_intertwine _ _ J.toAlgHom.toLinearMap.toContinuousLinearMap hI Y
  let H₀ := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
  have hH : H=exteriorHeatAmplified (a:=a) H₀ :=
    exterior_gaussian_observable_generator_amplified hQ p hp
  have hM := exterior_regional_idle_amplification_le (a:=a) (NormedSpace.exp (z • H₀))
  rw [exterior_regional_amp_exp,←hH] at hM
  have hd : 0<(Fintype.card n:ℝ) := by positivity
  have hcard :
      (Fintype.card n:ℝ)^2*(Real.sqrt (Fintype.card n:ℝ)*Real.exp ‖Q‖)=
        Real.exp ((5/2)*Real.log (Fintype.card n:ℝ)+‖Q‖) := by
    let d := (Fintype.card n:ℝ)
    change d^2*(Real.sqrt d*Real.exp ‖Q‖)=Real.exp ((5/2)*Real.log d+‖Q‖)
    have h₁ : Real.exp (2*Real.log d)=d^2 := by
      rw [show (2:ℝ)*Real.log d=Real.log d+Real.log d by ring,
        Real.exp_add,Real.exp_log hd,pow_two]
    have h₂ : Real.exp (Real.log d/2)=Real.sqrt d := by
      rw [←Real.log_sqrt hd.le,Real.exp_log (Real.sqrt_pos.2 hd)]
    rw [show (5/2:ℝ)*Real.log d+‖Q‖=2*Real.log d+(Real.log d/2+‖Q‖) by ring,
      Real.exp_add,Real.exp_add,h₁,h₂]
  have hh := hM.trans ((mul_le_mul_of_nonneg_left (gaussianHeisenberg_halfplane hQ p hp z hz)
    (sq_nonneg (Fintype.card n:ℝ))).trans_eq hcard)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro Y
  change ‖NormedSpace.exp (z • G) Y‖≤_
  rw [←norm_regionalMatrixReindex (Equiv.prodComm n a) (NormedSpace.exp (z • G) Y)]
  change ‖J (NormedSpace.exp (z • G) Y)‖≤_
  rw [hExp]
  have hJnorm : ‖J Y‖=‖Y‖ := norm_regionalMatrixReindex _ _
  exact ((NormedSpace.exp (z • H)).le_opNorm _).trans
    (by rw [hJnorm]; exact mul_le_mul_of_nonneg_right hh (norm_nonneg Y))

def exteriorRegionalIdleClock (Q : Matrix n n ℂ) : ℝ :=
  Real.exp 1*(1+((5/2)*Real.log (Fintype.card n:ℝ)+‖Q‖))

theorem exterior_regional_idle_smoothing {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian) {s : ℝ} (hs : 0<s) :
    let G := exteriorRegionalIdleGenerator (a:=a) hQ p
    s*‖NormedSpace.exp (s • G)*G‖≤exteriorRegionalIdleClock Q := by
  intro G
  have hc : 1≤(Fintype.card n:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty n)
  have hl := Real.log_nonneg hc
  let B := (5/2)*Real.log (Fintype.card n:ℝ)+‖Q‖
  apply exp_generator_smoothing G (B:=B) (by dsimp [B];positivity) _ _ hs
  · intro u hu
    let E := physicalIdleEmbedding (n:=n) (m:=a)
    exact gaussianRegionalSemigroup_norm_le (physicalEmbedding_hermitian E hQ)
      (fun i=>E (p i)) (fun i=>physicalEmbedding_hermitian E (hp i)) u hu.le
  · exact exterior_regional_idle_halfplane hQ p hp

theorem exterior_regional_idle_state_window {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian) {s t : ℝ} (hs : 0<s) (hst : s≤t)
    (ρ : Matrix (n×a) (n×a) ℂ) :
    let E := physicalIdleEmbedding (n:=n) (m:=a)
    let hR := physicalEmbedding_hermitian E hQ
    let r (j : j) := E (p j)
    matrixTraceNorm (gaussianStateEvolution hR r t ρ-gaussianStateEvolution hR r s ρ)≤
      ((exteriorRegionalIdleClock Q/s)*(t-s))*matrixTraceNorm ρ := by
  intro E hR r
  let G := exteriorRegionalIdleGenerator (a:=a) hQ p
  let A := fun u : ℝ=>NormedSpace.exp (u • G)
  have hr (j : j) : (r j).IsHermitian := physicalEmbedding_hermitian E (hp j)
  have hh := exp_generator_time_window G hs hst (fun _ hu=>exterior_regional_idle_smoothing hQ p hp hu)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ((norm_nonneg _).trans hh) (norm_nonneg _))
  intro X
  change ‖(X*(gaussianStateEvolution hR r t ρ-gaussianStateEvolution hR r s ρ)).trace‖≤_
  rw [mul_sub,Matrix.trace_sub,gaussianStateEvolution_trace_dual hR r hr,gaussianStateEvolution_trace_dual hR r hr]
  change ‖(A t X*ρ).trace-(A s X*ρ).trace‖≤_
  rw [←Matrix.trace_sub,←sub_mul]
  have ht' := (norm_trace_mul_le_opNorm_mul_traceNorm ((A t-A s) X) ρ).trans
    (mul_le_mul_of_nonneg_right (((A t-A s).le_opNorm X).trans
      (mul_le_mul_of_nonneg_right hh (norm_nonneg X))) (norm_nonneg _))
  exact ht'.trans_eq (by dsimp only [matrixTraceNorm];ring)

end TFIMCKG
