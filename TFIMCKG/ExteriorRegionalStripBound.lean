module
public import TFIMCKG.ExteriorRegionalStripSandwich
public import TFIMCKG.RegionalStateDistance
public import Mathlib.Analysis.Complex.Hadamard

/-! Boundary contractivity on the actual finite Gaussian channel.
In the middle of the strip no uniform dimension bound is needed:
three-lines only requires a finite upper bound for a fixed matrix size. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Complex.HadamardThreeLines
variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

theorem exterior_regional_strip_parts (Q : Matrix n n ℂ)
    (T : Matrix n n ℂ→L[ℂ]Matrix n n ℂ) (ρ : FaithfulDensityMatrix n) (z : ℂ) :
    let D := matrixLog ρ.matrix ρ.posDef
    let A := regionalExpo D z
    let B := regionalExpo Q (z/2)
    let C := regionalExpo Q (-(z/2))
    let P := regionalExpo D (1-z)
    regionalEntropyStrip Q T ρ z=((B*A*B)*T (C*P*C)).trace := by
  intro D A B C P
  have hB : NormedSpace.exp (z • ((1/2:ℂ) • Q))=B := by
    unfold B regionalExpo
    rw [smul_smul]
    congr 1
    ring
  have hC : NormedSpace.exp (z • (-((1/2:ℂ) • Q)))=C := by
    unfold C regionalExpo
    rw [smul_neg,←neg_smul,smul_smul]
    congr 1
    ring
  have hP : ρ.matrix*NormedSpace.exp (z • (-D))=P := exterior_regional_log_lift ρ z
  change (A*NormedSpace.exp (z • ((1/2:ℂ) • Q))*
    T (NormedSpace.exp (z • (-((1/2:ℂ) • Q)))*ρ.matrix*
      NormedSpace.exp (z • (-D))*NormedSpace.exp (z • (-((1/2:ℂ) • Q))))*
    NormedSpace.exp (z • ((1/2:ℂ) • Q))).trace=_
  rw [hB,hC,mul_assoc C ρ.matrix _,hP,Matrix.trace_mul_comm _ B]
  congr 1
  noncomm_ring

theorem exterior_regional_expo_unitary_of_re_zero (D : Matrix n n ℂ)
    (hD : D.IsHermitian) (z : ℂ) (hz : z.re=0) :
    regionalExpo D z∈unitary (Matrix n n ℂ) := by
  have hz' : z=(z.im:ℂ)*Complex.I := by
    simpa only [hz,Complex.ofReal_zero,zero_add] using (Complex.re_add_im z).symm
  change NormedSpace.exp (z • D)∈unitary (Matrix n n ℂ)
  exact (congrArg (fun w : ℂ=>NormedSpace.exp (w • D)) hz').symm ▸
    exterior_regional_imaginary_unitary D hD z.im

private theorem exterior_regional_strip_imaginary_densities (ρ : FaithfulDensityMatrix n)
    (z : ℂ) (hz : z.re=0) :
    let D := matrixLog ρ.matrix ρ.posDef
    matrixTraceNorm (regionalExpo D (1+z))=1 := by
  intro D
  have hD : D.IsHermitian := matrixLog_isHermitian _ _
  have he : regionalExpo D 1=ρ.matrix := by
    unfold regionalExpo
    rw [one_smul]
    exact exterior_regional_exp_log ρ
  rw [←exterior_regional_expo_add,he]
  have hu := exterior_regional_expo_unitary_of_re_zero D hD z hz
  have h := exterior_regional_traceNorm_unitaries ρ.matrix 1 (regionalExpo D z)
    (one_mem _) hu
  rw [one_mul,matrixTraceNorm_posSemidef_one ρ.posDef.posSemidef ρ.trace_one] at h
  exact h

theorem exterior_regional_gaussian_strip_left {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (ρ : FaithfulDensityMatrix n)
    (t : ℝ) (ht : 0≤t) (z : ℂ) (hz : z.re=0) :
    ‖regionalEntropyStrip Q (regionalStateExp hQ p t) ρ z‖≤1 := by
  rw [exterior_regional_strip_parts]
  let D := matrixLog ρ.matrix ρ.posDef
  let A := regionalExpo D z
  let B := regionalExpo Q (z/2)
  let C := regionalExpo Q (-(z/2))
  let P := regionalExpo D (1-z)
  change ‖((B*A*B)*regionalStateExp hQ p t (C*P*C)).trace‖≤1
  have hD : D.IsHermitian := matrixLog_isHermitian _ _
  have ha : A∈unitary (Matrix n n ℂ) := exterior_regional_expo_unitary_of_re_zero D hD z hz
  have hb : B∈unitary (Matrix n n ℂ) := exterior_regional_expo_unitary_of_re_zero Q hQ (z/2)
    (by rw [Complex.div_ofNat_re,hz,zero_div])
  have hc : C∈unitary (Matrix n n ℂ) := exterior_regional_expo_unitary_of_re_zero Q hQ (-(z/2))
    (by rw [Complex.neg_re,Complex.div_ofNat_re,hz,zero_div,neg_zero])
  have hT : ‖B*A*B‖≤1 := by
    rw [CStarRing.norm_mul_mem_unitary _ hb,CStarRing.norm_mem_unitary_mul _ hb,
      CStarRing.norm_of_mem_unitary ha]
  have hP : matrixTraceNorm P=1 := by
    unfold P
    rw [sub_eq_add_neg]
    exact exterior_regional_strip_imaginary_densities ρ (-z) (by rw [Complex.neg_re,hz,neg_zero])
  have hX : matrixTraceNorm (regionalStateExp hQ p t (C*P*C))≤1 := by
    rw [exterior_regional_state_eq]
    exact (gaussianStateEvolution_trace_norm_contractive hQ p hp t ht _).trans_eq
      ((exterior_regional_traceNorm_unitaries P C C hc hc).trans hP)
  exact (norm_trace_mul_le_opNorm_mul_traceNorm _ _).trans
    (by simpa only [one_mul] using mul_le_mul hT hX (norm_nonneg _) zero_le_one)

theorem exterior_regional_gaussian_strip_right {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (ρ : FaithfulDensityMatrix n)
    (t : ℝ) (ht : 0≤t) (z : ℂ) (hz : z.re=1) :
    ‖regionalEntropyStrip Q (regionalStateExp hQ p t) ρ z‖≤1 := by
  rw [exterior_regional_strip_parts]
  let D := matrixLog ρ.matrix ρ.posDef
  let A := regionalExpo D z
  let B := regionalExpo Q (z/2)
  let C := regionalExpo Q (-(z/2))
  let P := regionalExpo D (1-z)
  let U := regionalExpo Q (-1/2)
  let V := regionalExpo Q ((1-z)/2)
  let L := regionalExpo Q ((z-1)/2)
  let Y := V*P*V
  have hCV : C=U*V := by unfold C U V; rw [exterior_regional_expo_add]; congr 1; ring
  have hVC : C=V*U := by unfold C U V; rw [exterior_regional_expo_add]; congr 1; ring
  have hBU : B*U=L := by unfold B U L; rw [exterior_regional_expo_add]; congr 1; ring
  have hUB : U*B=L := by unfold B U L; rw [exterior_regional_expo_add]; congr 1; ring
  have hY : C*P*C=U*Y*U := by unfold Y; nth_rw 1 [hCV]; rw [hVC]; noncomm_ring
  have hT := exterior_regional_state_half_intertwine hQ p hp t Y
  change regionalStateExp hQ p t (U*Y*U)=U*regionalObsExp hQ p t Y*U at hT
  have hConj : ((B*A*B)*(U*regionalObsExp hQ p t Y*U)).trace =
      ((L*A*L)*regionalObsExp hQ p t Y).trace := by
    rw [show (B*A*B)*(U*regionalObsExp hQ p t Y*U)=
      (B*A*(B*U)*regionalObsExp hQ p t Y)*U by noncomm_ring,Matrix.trace_mul_comm _ U]
    rw [show U*(B*A*(B*U)*regionalObsExp hQ p t Y)=
      ((U*B)*A*(B*U))*regionalObsExp hQ p t Y by noncomm_ring,hUB,hBU]
  change ‖((B*A*B)*regionalStateExp hQ p t (C*P*C)).trace‖≤1
  rw [hY,hT,hConj,Matrix.trace_mul_comm]
  have hD : D.IsHermitian := matrixLog_isHermitian _ _
  have hh : (1-z).re=0 := by rw [Complex.sub_re,Complex.one_re,hz,sub_self]
  have hh' : (z-1).re=0 := by rw [Complex.sub_re,Complex.one_re,hz,sub_self]
  have hV : V∈unitary (Matrix n n ℂ) := exterior_regional_expo_unitary_of_re_zero Q hQ _
    (by rw [Complex.div_ofNat_re,hh,zero_div])
  have hL : L∈unitary (Matrix n n ℂ) := exterior_regional_expo_unitary_of_re_zero Q hQ _
    (by rw [Complex.div_ofNat_re,hh',zero_div])
  have hP : P∈unitary (Matrix n n ℂ) := exterior_regional_expo_unitary_of_re_zero D hD _ hh
  have hYn : ‖Y‖=1 := by
    unfold Y
    rw [CStarRing.norm_mul_mem_unitary _ hV,CStarRing.norm_mem_unitary_mul _ hV,
      CStarRing.norm_of_mem_unitary hP]
  have ho : ‖regionalObsExp hQ p t Y‖≤1 := by
    change ‖NormedSpace.exp (t • (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap) Y‖≤_
    exact ((NormedSpace.exp (t • (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap)).le_opNorm Y).trans
      (by rw [hYn,mul_one]; exact gaussianRegionalSemigroup_norm_le hQ p hp t ht)
  have ha : matrixTraceNorm (L*A*L)=1 := by
    rw [exterior_regional_traceNorm_unitaries A L L hL hL]
    unfold A
    have he : z=1+(z-1) := by ring
    conv_lhs => rw [he]
    exact exterior_regional_strip_imaginary_densities ρ (z-1) hh'
  exact (norm_trace_mul_le_opNorm_mul_traceNorm _ _).trans
    (by rw [ha,mul_one]; exact ho)

private def regBound {E : Type*} [Norm E] (f : ℂ→E) : Prop :=
  ∃ C : ℝ,0≤C ∧ ∀ z∈verticalClosedStrip 0 1,‖f z‖≤C

private theorem regBound_mul {E : Type*} [NormedRing E] {f g : ℂ→E}
    (hf : regBound f) (hg : regBound g) : regBound (fun z=>f z*g z) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  exact ⟨F*G,mul_nonneg hF hG,fun z hz=>(norm_mul_le _ _).trans
    (mul_le_mul (hf z hz) (hg z hz) (norm_nonneg _) hF)⟩

private theorem regBound_map {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℂ V] [NormedSpace ℂ W]
    (T : V→L[ℂ]W) {f : ℂ→V} (hf : regBound f) : regBound (fun z=>T (f z)) := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨‖T‖*C,mul_nonneg (norm_nonneg _) hC,fun z hz=>(T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _))⟩

private theorem regBound_expo (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (f : ℂ→ℂ) (h : ∀z∈verticalClosedStrip 0 1,|(f z).re|≤1) :
    regBound (fun z=>regionalExpo H (f z)) :=
  ⟨Real.exp ‖H‖,Real.exp_nonneg _,fun z hz=>by
    change ‖NormedSpace.exp (f z • H)‖≤_
    simpa only [one_mul] using exterior_regional_norm_exp_of_re_bound H hH (f z) 1 (h z hz)⟩

theorem exterior_regional_gaussian_strip_bdd {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (T : Matrix n n ℂ→L[ℂ]Matrix n n ℂ) (ρ : FaithfulDensityMatrix n) :
    BddAbove ((norm ∘ regionalEntropyStrip Q T ρ) '' verticalClosedStrip 0 1) := by
  let D := matrixLog ρ.matrix ρ.posDef
  let tr := (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap
  have hD : D.IsHermitian := matrixLog_isHermitian _ _
  have hz (z : ℂ) (h : z∈verticalClosedStrip 0 1) : 0≤z.re ∧ z.re≤1 := h
  have ha := regBound_expo D hD (fun z=>z)
    (fun z h=>abs_le.mpr ⟨by linarith only [(hz z h).1],(hz z h).2⟩)
  have hb := regBound_expo Q hQ (fun z : ℂ=>z/2) (by
    intro z h
    change |(z/2).re|≤1
    rw [Complex.div_ofNat_re]
    exact abs_le.mpr ⟨by linarith only [(hz z h).1],by linarith only [(hz z h).2]⟩)
  have hc := regBound_expo Q hQ (fun z : ℂ=>-(z/2)) (by
    intro z h
    change |(-(z/2)).re|≤1
    rw [Complex.neg_re,Complex.div_ofNat_re,abs_neg]
    exact abs_le.mpr ⟨by linarith only [(hz z h).1],by linarith only [(hz z h).2]⟩)
  have hd := regBound_expo D hD (fun z : ℂ=>1-z) (by
    intro z h
    change |(1-z).re|≤1
    rw [Complex.sub_re,Complex.one_re]
    exact abs_le.mpr ⟨by linarith only [(hz z h).2],by linarith only [(hz z h).1]⟩)
  obtain ⟨C,hC,hh⟩ := regBound_map tr (regBound_mul (regBound_mul (regBound_mul hb ha) hb)
    (regBound_map T (regBound_mul (regBound_mul hc hd) hc)))
  refine ⟨C,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change ‖regionalEntropyStrip Q T ρ z‖≤C
  rw [exterior_regional_strip_parts]
  exact hh z hz

theorem exterior_regional_gaussian_strip_disk {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (ρ : FaithfulDensityMatrix n)
    (t : ℝ) (ht : 0≤t) (z : ℂ) (hz : z∈Metric.ball (1/2:ℂ) (1/2:ℝ)) :
    ‖regionalEntropyStrip Q (regionalStateExp hQ p t) ρ z‖≤1 := by
  let f := regionalEntropyStrip Q (regionalStateExp hQ p t) ρ
  have hF : Differentiable ℂ f := regional_entropy_strip_differentiable Q _ ρ
  have hH : DiffContOnCl ℂ f (verticalStrip 0 1) :=
    ⟨hF.differentiableOn,hF.continuous.continuousOn⟩
  have hzd : |z.re-(1/2:ℝ)|<1/2 := by
    have h := Complex.abs_re_le_norm (z-(1/2:ℂ))
    rw [Complex.sub_re,Complex.div_ofNat_re,Complex.one_re] at h
    exact h.trans_lt (by simpa only [Metric.mem_ball,dist_eq_norm] using hz)
  have hz' : z∈verticalClosedStrip 0 1 := by
    have h := abs_lt.mp hzd
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hh := norm_le_interp_of_mem_verticalClosedStrip₀₁' f hz' hH
    (exterior_regional_gaussian_strip_bdd hQ _ ρ)
    (a:=1) (b:=1)
    (fun w hw=>exterior_regional_gaussian_strip_left hQ p hp ρ t ht w hw)
    (fun w hw=>exterior_regional_gaussian_strip_right hQ p hp ρ t ht w hw)
  simpa only [Real.one_rpow,mul_one] using hh

end TFIMCKG
