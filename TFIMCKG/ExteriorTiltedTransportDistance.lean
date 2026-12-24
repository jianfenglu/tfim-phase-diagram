module
public import TFIMCKG.ExteriorTiltedPhysicalDefectCut
public import TFIMCKG.ExteriorTiltedInactiveShell

/-! Pointwise source/defect commutator in (6.5)/(6.7), with the same
physical paired cuts and no near-distance assumption. The actual
source cut at radius zero vanishes, giving a uniform generator norm. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000 in
theorem exterior_tilted_transport_distance_commutator
    {L : ℕ} (b : Boundary) (i x : Site L)
    (U : ℝ→ExteriorLROp (Site L)) (T : ExteriorLROp (Site L))
    (P : ℕ→ExteriorLROp (Site L)) (hP0 : P 0=0)
    (C α C' α' t : ℝ) (hC : 0≤C) (hα : 0<α) (hC' : 0≤C') (hα' : 0<α')
    (hU : exteriorLRBothOrientations L b U C α)
    (ht : t∈Icc (0:ℝ) 1) (hUU : star (U t)*U t=1)
    (hP : ∀r,exteriorDoubledLocalCLM (spinLightConeBall b x r:Set (Site L)) (P r))
    (hE : ∀r,‖T-P r‖≤C'*Real.exp (-α'*Real.sqrt (Real.sqrt (r:ℝ)))) :
    let D := U t*exteriorTiltVacuumComplement i*star (U t)
    let A := 2*(C'+2*C'*C)*Real.exp (min α α'/Real.sqrt (Real.sqrt 4))
    let a := min α α'/Real.sqrt (Real.sqrt 4)
    ‖exteriorTiltCLMComm T D‖≤A*
      Real.exp (-a*Real.sqrt (Real.sqrt ((tfimCutGraph L b).dist i x:ℝ))) := by
  intro D A a
  let d := (tfimCutGraph L b).dist i x
  have ha : 0<a := by unfold a; positivity
  obtain ⟨_,_,hDn,_,_⟩ := exterior_tilted_physical_defect_cut b i 1 (by norm_num)
    U C α t hC hα hU ht hUU
  have hT : ‖T‖≤C' := by simpa [hP0] using hE 0
  by_cases hd : 2≤d
  · let r := d/2
    have hr₀ : 0<r := by unfold r; omega
    have hrd : 2*r≤d := by unfold r; omega
    have h := exterior_tilt_transport_source_commutator b i x r hr₀ hrd U
      (exteriorTiltVacuumComplement i) T (P r) (exterior_tilt_vacuum_complement_local i)
      (hP r) C α (C'*Real.exp (-α'*Real.sqrt (Real.sqrt (r:ℝ)))) hU (hE r) ht
    have hDr : (d:ℝ)/4≤(r:ℝ) := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
      have hh : d≤r*4 := by unfold r; omega
      exact_mod_cast hh
    have hRoot : Real.sqrt (Real.sqrt (d:ℝ))/Real.sqrt (Real.sqrt 4)≤
        Real.sqrt (Real.sqrt (r:ℝ)) := by
      have hroot:=Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hDr)
      rwa [Real.sqrt_div (by positivity : 0≤(d:ℝ)),Real.sqrt_div (Real.sqrt_nonneg _)] at hroot
    have hexp (z : ℝ) (hz : 0≤z) (hz₁ : min α α'≤z) :
        Real.exp (-z*Real.sqrt (Real.sqrt (r:ℝ)))≤
          Real.exp (-a*Real.sqrt (Real.sqrt (d:ℝ))) := by
      apply Real.exp_le_exp.mpr
      have h₁:=mul_le_mul_of_nonneg_left hRoot hz
      have h₂:=mul_le_mul_of_nonneg_right hz₁
        (show 0≤Real.sqrt (Real.sqrt (d:ℝ))/Real.sqrt (Real.sqrt 4) by positivity)
      unfold a
      have hh : -(min α α' / Real.sqrt (Real.sqrt 4))*Real.sqrt (Real.sqrt (d:ℝ))=
          -(min α α'*(Real.sqrt (Real.sqrt (d:ℝ))/Real.sqrt (Real.sqrt 4))) := by ring
      rw [hh]
      linarith only [h₁,h₂]
    have hExp₁ : Real.exp (-α'*Real.sqrt (Real.sqrt (r:ℝ)))≤1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα'.le) (by positivity))
    have he : C'*Real.exp (-α'*Real.sqrt (Real.sqrt (r:ℝ)))≤C' :=
      mul_le_of_le_one_right hC' hExp₁
    have hE₁ := mul_le_mul_of_nonneg_left (hexp α' hα'.le (min_le_right ..)) hC'
    have hE₂ := hexp α hα.le (min_le_left ..)
    have hN := exterior_tilt_vacuum_complement_norm i
    have hx := h.trans (show _ ≤ 2*(C'+2*C'*C)*Real.exp (-a*Real.sqrt (Real.sqrt (d:ℝ))) by
      calc
        _ ≤ 2*((C'*Real.exp (-a*Real.sqrt (Real.sqrt (d:ℝ))))*1+
          (C'+C')*(C*1*Real.exp (-a*Real.sqrt (Real.sqrt (d:ℝ))))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply add_le_add
          · exact mul_le_mul hE₁ hDn (norm_nonneg _) (by positivity)
          · apply mul_le_mul (add_le_add hT he) _ (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hN hC) hE₂ (Real.exp_pos _).le (by positivity)
        _ = _ := by ring)
    apply hx.trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    unfold A
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp ha.le)
  · have hd₁ : d≤1 := by omega
    have hroot : Real.sqrt (Real.sqrt (d:ℝ))≤1 := by
      simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast hd₁ : (d:ℝ)≤1))
    have h := exterior_tilt_clm_comm_norm T D
    apply h.trans
    calc
      _ ≤ 2*C'*1 := by gcongr
      _ ≤ 2*(C'+2*C'*C) := by nlinarith only [mul_nonneg hC' hC]
      _ = 2*(C'+2*C'*C)*Real.exp 0 := by simp
      _ ≤ _ := by
        change (2*(C'+2*C'*C))*Real.exp 0≤((2*(C'+2*C'*C))*Real.exp a)*
          Real.exp (-a*Real.sqrt (Real.sqrt (d:ℝ)))
        rw [mul_assoc (2*(C'+2*C'*C)),←Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hroot ha.le])

end TFIMCKG
