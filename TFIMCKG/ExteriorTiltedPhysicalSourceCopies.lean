module
public import TFIMCKG.DisorderedManuscriptSources
public import TFIMCKG.ExteriorTiltedPhysicalSlabSupport

/-! Group the norm-one source copies of the actual unitary flow before
feeding the slab estimates. The trimming is on physical Hamiltonian
labels, not on an independently rounded family of generator copies. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
variable {L m : ℕ} {b : Boundary}

theorem exterior_tilt_phys_label_deriv (K g : ℝ) (j : CutTermLabel L b) (u : ℝ) :
    HasDerivAt (exteriorTiltPhysicalTerm (disorderedManuscriptK K) (disorderedManuscriptG g) j)
      (cutTermMatrix (disorderedManuscriptKd K u) (disorderedManuscriptGd g u) j) u := by
  have hJ := disorderedManuscriptK_deriv K u
  have hG := disorderedManuscriptG_deriv g u
  cases j with
  | inl x =>
    apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro c
    simpa only [exteriorTiltPhysicalTerm,cutTermMatrix,cutFieldTerm,Matrix.smul_apply,
      ←Complex.coe_smul,Pi.neg_apply] using hG.neg.smul_const (pauliX x a c)
  | inr j =>
    apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro c
    simpa only [exteriorTiltPhysicalTerm,cutTermMatrix,cutBondTerm,Matrix.smul_apply,
      ←Complex.coe_smul,Pi.neg_apply] using hJ.neg.smul_const (spinCutBond j.1 a c)

theorem exterior_tilt_phys_label_deriv_sum_copies (K g : ℝ) (m : ℕ) (hm : 0<m)
    (j : CutTermLabel L b) (u : ℝ) :
    (∑ l : Fin m,disorderedManuscriptSource K g m (j,l) u)=
      cutTermMatrix (disorderedManuscriptKd K u) (disorderedManuscriptGd g u) j := by
  simp only [disorderedManuscriptSource,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ←Nat.cast_smul_eq_nsmul ℂ]
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  cases j <;> simp only [cutTermMatrix,cutBondTerm,cutFieldTerm,smul_smul] <;>
    congr 1 <;> push_cast <;> field_simp

theorem exterior_tilt_phys_normalized_source_copies {Q : SpinCutMatrix (Site L)} (hQ : Q.IsHermitian)
    (K g : ℝ) (m : ℕ) (hm : 0<m) (j : CutTermLabel L b) (u : ℝ) :
    (∑ l : Fin m,exteriorNormalizedGibbsSource hQ (disorderedManuscriptSource K g m (j,l) u))=
    exteriorNormalizedGibbsSource hQ
      (cutTermMatrix (disorderedManuscriptKd K u) (disorderedManuscriptGd g u) j) := by
  rw [←exterior_normalized_source_sum,exterior_tilt_phys_label_deriv_sum_copies K g m hm j u]

theorem exterior_tilt_phys_residual_copies {Q : SpinCutMatrix (Site L)} (hQ : Q.IsHermitian)
    (K g : ℝ) (m : ℕ) (hm : 0<m) (j : CutTermLabel L b) (u : ℝ)
    (Tx : DisorderedManuscriptSourceLabel L b m→ℝ→ExteriorLROp (Site L))
    (D : ExteriorLROp (Site L)) (Ω : ExteriorSpinHilbert (Site L)) :
    D ((exteriorNormalizedGibbsSource hQ
      (cutTermMatrix (disorderedManuscriptKd K u) (disorderedManuscriptGd g u) j)-
      (∑ l : Fin m,Tx (j,l) u)) Ω)=
      ∑ l : Fin m,D ((exteriorNormalizedGibbsSource hQ
        (disorderedManuscriptSource K g m (j,l) u)-Tx (j,l) u) Ω) := by
  rw [←exterior_tilt_phys_normalized_source_copies hQ K g m hm j u,←Finset.sum_sub_distrib]
  simp only [sum_apply,map_sum]

theorem exterior_tilt_phys_residual_copies_bound {Q : SpinCutMatrix (Site L)} (hQ : Q.IsHermitian)
    (K g : ℝ) (m : ℕ) (hm : 0<m) (j : CutTermLabel L b) (u : ℝ)
    (Tx : DisorderedManuscriptSourceLabel L b m→ℝ→ExteriorLROp (Site L))
    (D : ExteriorLROp (Site L)) (Ω : ExteriorSpinHilbert (Site L)) (k : ℝ)
    (h : ∀ l : Fin m,‖D ((exteriorNormalizedGibbsSource hQ
      (disorderedManuscriptSource K g m (j,l) u)-Tx (j,l) u) Ω)‖≤k) :
    ‖D ((exteriorNormalizedGibbsSource hQ
      (cutTermMatrix (disorderedManuscriptKd K u) (disorderedManuscriptGd g u) j)-
      (∑ l : Fin m,Tx (j,l) u)) Ω)‖≤(m:ℝ)*k := by
  rw [exterior_tilt_phys_residual_copies hQ K g m hm j u Tx D Ω]
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun l _=>h l).trans_eq (by simp [nsmul_eq_mul]))

end TFIMCKG
