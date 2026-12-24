module
public import TFIMCKG.CriticalTFIMDarkCutShellError
public import TFIMCKG.CriticalDissipativePhysicalInfluence
public import TFIMCKG.CriticalDissipativeTFIMRow
public import TFIMCKG.CriticalDarkIntegratedLift

/-! The actual Gaussian doubled generator stays local after retaining
an arbitrary set of centers. It is essential that the saturated member
at each retained center is the full, dark jump. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator CStarAlgebra

def criticalTFIMCenterAuxGen (L : ℕ) (b : Boundary) (K g : ℝ)
    (S : Finset (Site L)) : CriticalPhysicalGen (Site L) :=
  ∑ x∈S, criticalAuxDarkIntegralGenerator criticalGaussianPauliClockMeasure
    (fun p : Fin 3×(ℝ×ℝ)=>tfimCriticalDarkJump L b K g x p.1 p.2.1 p.2.2)

set_option maxHeartbeats 1800000 in
theorem criticalTFIMDarkUniformInfluence (K g : ℝ) :
    ∃ μ κ : ℝ,0<μ ∧ 0≤κ ∧ ∀ (L : ℕ) (b : Boundary)
      (S X : Finset (Site L)) (hX : X.Nonempty) (y : Site L)
      (B : TFIMCellOp L) (hB : exteriorDoubledLocalCLM ({y}:Set (Site L)) B)
      (t : ℝ) (ht : 0≤t),
      ‖criticalPauliPairedInfluence X
        (criticalDissipativeEndExp (t•criticalTFIMCenterAuxGen L b K g S) B)‖≤
        (2*‖B‖)*criticalDissipativeWeight (fun z=>((tfimCutGraph L b).dist z y:ℝ)) μ X*
          Real.exp (κ*t) := by
  obtain ⟨C,a,hC,ha,hShell⟩ := criticalTFIMDarkCutShell_error K g
  obtain ⟨κ,hκ,hRow⟩ := criticalTFIMBallShellRow_uniform C a hC ha
  refine ⟨a/4,κ,by linarith,hκ,?_⟩
  intro L b S X hX y B hB t ht
  let μ (_ : Site L) := criticalGaussianPauliClockMeasure
  let N := exteriorLRBallSaturation (L:=L) b
  let Z (x : Site L) (r : ℕ) := spinLightConeBall b x (r+1)
  let J (x : Site L) (r : ℕ) (p : Fin 3×(ℝ×ℝ)) :=
    if x∈S then criticalTFIMDarkCutMatrixFamily L b K g x r p else 0
  have h0 (x : Site L) (p : Fin 3×(ℝ×ℝ)) : J x 0 p=0 := by
    simp [J,criticalTFIMDarkCutMatrixFamily_zero]
  have hI (x : Site L) (r : ℕ) :
      Integrable (fun p=>criticalDissipativeMatrixJump (J x r p)) (μ x) ∧
      Integrable (fun p=>criticalDissipativeMatrixConj (J x r p)) (μ x) ∧
      Integrable (fun p=>(J x r p)ᴴ*J x r p) (μ x) := by
    by_cases hx : x∈S
    · simpa only [J,hx,ite_true,μ] using criticalTFIMDarkCutMatrixFamily_integrable L b K g x r
    · simp only [J,hx,ite_false]
      exact criticalDissipativeMatrix_integrable_of_square (μ x)
        (fun _ => (0:SpinCutMatrix (Site L×Bool))) continuous_const.aestronglyMeasurable
        (by simp)
  have hMono (x : Site L) : Monotone (Z x) := by
    intro j k h y' hy'
    exact (mem_spinLightConeBall_iff_dist b x y' _).mpr
      ((mem_spinLightConeBall_iff_dist b x y' _).mp hy' |>.trans_le (Nat.succ_le_succ h))
  have hne (x : Site L) (r : ℕ) : (Z x r).Nonempty :=
    ⟨x,(mem_spinLightConeBall_iff_dist b x x _).mpr (by simp)⟩
  have hSup (x : Site L) (r : ℕ) (p : Fin 3×(ℝ×ℝ)) (k : ℕ) (hk : k∈({r,r+1}:Finset ℕ)) :
      exteriorDoubledLocalCLM (Z x r : Set (Site L)) (exteriorLRPairedMap (Site L) (J x k p)) ∧
      exteriorDoubledLocalCLM (Z x r : Set (Site L)) (star (exteriorLRPairedMap (Site L) (J x k p))) := by
    by_cases hx : x∈S
    · have hk' : k≤r+1 := by simp only [Finset.mem_insert,Finset.mem_singleton] at hk; omega
      simpa only [J,hx,ite_true,Z] using criticalTFIMDarkCutMatrixFamily_support L b K g x r k hk' p
    · simp only [J,hx,ite_false,map_zero,ContinuousLinearMap.star_eq_adjoint]
      have h₁ := exterior_doubled_local_clm_one (ι:=Site L) (Z x r : Set (Site L))
      have hz : exteriorDoubledLocalCLM (Z x r : Set (Site L)) (0:TFIMCellOp L) := by
        simpa using exterior_doubled_local_clm_sub h₁ h₁
      exact ⟨hz,hz⟩
  let Q (j : Site L×Fin N) := criticalPhysicalShell μ J N j
  have hW (j : Site L×Fin N) : ‖Q j‖≤C*Real.exp (-a*(j.2.val:ℝ)) := by
    by_cases hs : j.1∈S
    · simpa only [Q,criticalPhysicalShell,criticalPhysicalCutGen,J,hs,ite_true,μ,
        criticalTFIMCutClockGen] using hShell L b j.1 j.2.val
    · have hz : criticalAuxDarkJump (0:TFIMCellOp L)=0 := by
        ext A : 1; simp [criticalAuxDarkJump_apply]
      have he : Q j=0 := by simp [Q,criticalPhysicalShell,criticalPhysicalCutGen,J,hs,hz]
      rw [he]
      have hzero : ‖(0:CriticalPhysicalGen (Site L))‖=0 :=
        ContinuousLinearMap.opNorm_zero (E:=CriticalPairedOp (Site L))
          (F:=CriticalPairedOp (Site L)) (σ₁₂:=RingHom.id ℂ)
      rw [hzero]
      positivity
  have hD : (∑ x,criticalPhysicalCutGen μ J x N)=criticalTFIMCenterAuxGen L b K g S := by
    unfold criticalTFIMCenterAuxGen
    change (∑ x,criticalPhysicalCutGen μ J x N)=∑ x∈S,_
    have hz : criticalAuxDarkJump (0:TFIMCellOp L)=0 := by ext A : 1; simp [criticalAuxDarkJump_apply]
    have hFilter : (Finset.univ.filter (fun x=>x∈S))=S := by ext; simp
    conv_rhs => rw [←hFilter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x∈S
    · simp only [hx,ite_true,criticalPhysicalCutGen,μ,J,criticalAuxDarkIntegralGenerator]
      apply integral_congr_ae
      exact ae_of_all _ fun p=>congrArg criticalAuxDarkJump
        (criticalTFIMDarkCutMatrixFamily_saturated L b K g x N le_rfl p)
    · simp [hx,criticalPhysicalCutGen,μ,J,hz]
  rw [←hD]
  exact criticalPhysicalDissipativeInfluence μ J N Z hMono hne h0
    (fun x r=>(hI x r).1) (fun x r=>(hI x r).2.1) (fun x r=>(hI x r).2.2)
    (fun x r=>ae_of_all _ fun p k hk=>hSup x r p k hk)
    (fun z=>((tfimCutGraph L b).dist z y:ℝ)) (a/4) κ (by positivity) hκ
    (fun j=>2*((j.2.val:ℝ)+1))
    (fun j x hx z hz=>criticalTFIMBallShell_distance_variation b j.1 x z y j.2.val hx hz)
    (hRow L b N (fun j=>‖Q j‖) hW) X {y} hX
    (fun z hz=>by have he := Finset.mem_singleton.mp hz; subst z; simp)
    B (by simpa using hB) t ht

end TFIMCKG
