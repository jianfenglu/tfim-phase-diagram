module
public import TFIMCKG.DisorderedManuscriptPath
public import TFIMCKG.ExteriorLRGibbsFlow
public import Mathlib.Analysis.Calculus.Deriv.Prod
/-! The literal derivative terms, duplicated when necessary to be
contractions without changing either the Hamiltonian sum or the chosen
physical support. The multiplicity at an anchor is at most 5m. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator

variable {N : ℕ} {b : Boundary}

abbrev DisorderedManuscriptSourceLabel (N : ℕ) (b : Boundary) (m : ℕ) :=
  CutTermLabel N b × Fin m

def disorderedManuscriptSourceAnchor (m : ℕ) (j : DisorderedManuscriptSourceLabel N b m) : Site N :=
  (cutTermSupport_nonempty j.1).choose

def disorderedManuscriptSource (K g : ℝ) (m : ℕ)
    (j : DisorderedManuscriptSourceLabel N b m) (s : ℝ) : SpinCutMatrix (Site N) :=
  cutTermMatrix (disorderedManuscriptKd K s/(m:ℝ)) (disorderedManuscriptGd g s/(m:ℝ)) j.1

theorem disorderedManuscriptSource_siteCount (m : ℕ) (v : Site N) :
    ((Finset.univ : Finset (DisorderedManuscriptSourceLabel N b m)).filter
      (fun j=>disorderedManuscriptSourceAnchor m j=v)).card≤5*m := by
  let T := (Finset.univ : Finset (CutTermLabel N b)).filter (fun j=>v∈cutTermSupport j)
  have hSub :
      ((Finset.univ : Finset (DisorderedManuscriptSourceLabel N b m)).filter
        (fun j=>disorderedManuscriptSourceAnchor m j=v)) ⊆ T.product Finset.univ := by
    intro j hj
    have he := (Finset.mem_filter.mp hj).2
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Finset.mem_univ _⟩
    rw [←he]
    exact (cutTermSupport_nonempty j.1).choose_spec
  have h := Finset.card_le_card hSub
  change _ ≤ (T ×ˢ (Finset.univ : Finset (Fin m))).card at h
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (card_cutTermLabel_incident b v))

theorem disorderedManuscriptSource_support (K g : ℝ) (m : ℕ)
    (j : DisorderedManuscriptSourceLabel N b m) (s : ℝ) :
    disorderedManuscriptSource K g m j s ∈
      spinCutAlgebra (spinLightConeBall b (disorderedManuscriptSourceAnchor m j) 2:Set (Site N)) := by
  apply exterior_spinCut_mono _ (cutTerm_mem_support _ _ j.1)
  intro y hy
  let a := disorderedManuscriptSourceAnchor m j
  have ha : a∈cutTermSupport j.1 := (cutTermSupport_nonempty j.1).choose_spec
  apply (mem_spinLightConeBall_iff_dist b a y 2).2
  rcases cutTermSupport_pair_eq_or_adj j.1 ha hy with he|he
  · subst y; simp
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr he]; decide

theorem disorderedManuscriptSource_hermitian (K g : ℝ) (m : ℕ)
    (j : DisorderedManuscriptSourceLabel N b m) (s : ℝ) :
    (disorderedManuscriptSource K g m j s).IsHermitian :=
  cutTerm_isHermitian _ _ _

theorem disorderedManuscriptSource_continuous (K g : ℝ) (m : ℕ)
    (j : DisorderedManuscriptSourceLabel N b m) :
    Continuous (disorderedManuscriptSource K g m j) := by
  obtain ⟨hJ,hG⟩ := disorderedManuscript_continuous_rate K g
  rcases j with ⟨j,k⟩
  cases j with
  | inl x =>
    exact (Complex.continuous_ofReal.comp (hG.div_const (m:ℝ)).neg).smul continuous_const
  | inr e =>
    exact (Complex.continuous_ofReal.comp (hJ.div_const (m:ℝ)).neg).smul continuous_const

theorem disorderedManuscriptSource_norm (K g : ℝ) (hK : 0≤K) (hg : 0≤g)
    (m : ℕ) (hm : 0<m) (hmK : 3*K≤(m:ℝ)) (hmg : 3*g≤(m:ℝ))
    (j : DisorderedManuscriptSourceLabel N b m) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    ‖disorderedManuscriptSource K g m j s‖≤1 := by
  obtain ⟨hJ,hG⟩ := disorderedManuscript_derivatives_bound K g hK hg s hs
  apply (cutTerm_norm_le _ _ j.1).trans
  have hm' : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  refine max_le ?_ ?_
  · rw [abs_div,abs_of_pos hm']
    exact (div_le_one hm').mpr (hJ.trans hmK)
  · rw [abs_div,abs_of_pos hm']
    exact (div_le_one hm').mpr (hG.trans hmg)

private theorem disorderedManuscriptCutTerm_sum (J g : ℝ) :
    (∑ j : CutTermLabel N b,cutTermMatrix J g j)=hamiltonian N b J g := by
  rw [hamiltonian_eq_spinCut_sum,Fintype.sum_sum_type]
  dsimp only [cutTermMatrix]
  rw [add_comm]
  congr 1
  exact Finset.sum_attach _ _

private theorem disorderedManuscriptCutTerm_duplicate (K g : ℝ) (m : ℕ) (hm : 0<m) (s : ℝ) :
    (∑ j : DisorderedManuscriptSourceLabel N b m,disorderedManuscriptSource K g m j s) =
      ∑ j : CutTermLabel N b,cutTermMatrix (disorderedManuscriptKd K s) (disorderedManuscriptGd g s) j := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [disorderedManuscriptSource,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ←Nat.cast_smul_eq_nsmul ℂ]
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  cases j <;> simp only [cutTermMatrix,cutBondTerm,cutFieldTerm,smul_smul] <;>
    congr 1 <;> push_cast <;> field_simp

theorem disorderedManuscriptSource_derivative (K g : ℝ) (m : ℕ) (hm : 0<m) (s : ℝ) :
    HasDerivAt (fun t=>hamiltonian N b (disorderedManuscriptK K t) (disorderedManuscriptG g t))
      (∑ j : DisorderedManuscriptSourceLabel N b m,disorderedManuscriptSource K g m j s) s := by
  have hJ := disorderedManuscriptK_deriv K s
  have hG := disorderedManuscriptG_deriv g s
  have hEach (j : CutTermLabel N b) :
      HasDerivAt (fun t=>cutTermMatrix (disorderedManuscriptK K t) (disorderedManuscriptG g t) j)
        (cutTermMatrix (disorderedManuscriptKd K s) (disorderedManuscriptGd g s) j) s := by
    cases j with
    | inl x =>
      apply hasDerivAt_pi.mpr
      intro u
      apply hasDerivAt_pi.mpr
      intro v
      simpa only [cutTermMatrix,cutFieldTerm,Matrix.smul_apply,←Complex.coe_smul,Pi.neg_apply]
        using hG.neg.smul_const (pauliX x u v)
    | inr e =>
      apply hasDerivAt_pi.mpr
      intro u
      apply hasDerivAt_pi.mpr
      intro v
      simpa only [cutTermMatrix,cutBondTerm,Matrix.smul_apply,←Complex.coe_smul,Pi.neg_apply]
        using hJ.neg.smul_const (spinCutBond e.1 u v)
  rw [disorderedManuscriptCutTerm_duplicate K g m hm s]
  have hh := HasDerivAt.fun_sum (u:=(Finset.univ : Finset (CutTermLabel N b))) (fun j _=>hEach j)
  simpa only [disorderedManuscriptCutTerm_sum] using hh

/-- One possible uniform source multiplicity, stated independently of lattice size. -/
theorem disorderedManuscriptSource_copy_choice (K g : ℝ) :
    ∃ m : ℕ,0<m ∧ 3*K≤(m:ℝ) ∧ 3*g≤(m:ℝ) := by
  let m := max 1 ⌈max (3*K) (3*g)⌉₊
  have hm : 0<m := zero_lt_one.trans_le (le_max_left _ _)
  have h : max (3*K) (3*g)≤(m:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈max (3*K) (3*g)⌉₊)
  exact ⟨m,hm,(le_max_left _ _).trans h,(le_max_right _ _).trans h⟩

end TFIMCKG
