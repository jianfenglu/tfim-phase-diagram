module
public import TFIMCKG.RegionalPartnerSource
public import TFIMCKG.SpinRegionLightCone

/-! Genuine physical localization of the manuscript's dressed source:
no assumed real-time cutoff remains when the undressed observable is local. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators Interval

private theorem mono_spinAlg {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : Set ι}
    (hST : S ⊆ T) : spinCutAlgebra S ≤ spinCutAlgebra T := by
  apply Algebra.adjoin_mono
  rintro P ⟨x,hx,hP⟩
  exact ⟨x,hST hx,hP⟩

private theorem tfim_all_labels (L : ℕ) (b : Boundary) (K g : ℝ) :
    ∑ i : CutTermLabel L b, cutTermMatrix K g i = hamiltonian L b K g := by
  rw [hamiltonian_eq_spinCut_sum,Fintype.sum_sum_type]
  dsimp only [cutTermMatrix]
  rw [add_comm]; congr 1
  exact Finset.sum_attach _ _

private theorem activeLabel_of_support {L : ℕ} (b : Boundary) (S : Finset (Site L))
    (j : CutTermLabel L b) (hj : cutTermSupport j ⊆ S) : j ∈ cutActiveLabels b S := by
  cases j with
  | inl x => exact Finset.inl_mem_disjSum.mpr (hj (Finset.mem_singleton_self _))
  | inr e => exact Finset.inr_mem_disjSum.mpr (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨e.2,hj⟩))

/-- A term incident on a source in the ℓ-ball is contained in the (ℓ+1)-ball.
No nonwrapping assumption is made. -/
theorem tfim_incident_term_ball {L : ℕ} (b : Boundary) (x : Site L) (ℓ : ℕ) (W : Finset (Site L))
    (hW : W ⊆ spinLightConeBall b x ℓ) (j : CutTermLabel L b) (hj : ¬ Disjoint (cutTermSupport j) W) :
    cutTermSupport j ⊆ spinLightConeBall b x (ℓ+1) := by
  obtain ⟨y,hy,hW'⟩ := Finset.not_disjoint_iff.mp hj
  have hd := (mem_spinLightConeBall_iff_dist b _ _ _).mp (hW hW')
  intro z hz
  apply (mem_spinLightConeBall_iff_dist b _ _ _).mpr
  rcases cutTermSupport_pair_eq_or_adj j hy hz with h|h
  · subst z; omega
  · have ha := (tfimCutGraph_reachable b x y).dist_triangle_left z
    have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
    omega

private theorem prefBall_mono {L : ℕ} (b : Boundary) (x : Site L) {a c : ℕ} (h : a ≤ c) :
    spinLightConeBall b x a ⊆ spinLightConeBall b x c := fun _ hy =>
      (mem_spinLightConeBall_iff_dist b _ _ _).mpr (((mem_spinLightConeBall_iff_dist b _ _ _).mp hy).trans_le h)

/-- The full local commutator is supported on the one-step enlargement
and is unchanged by cutting the Hamiltonian outside any larger ball. -/
theorem tfim_commutator_supported_and_cut (L : ℕ) (b : Boundary) (K g : ℝ) (x : Site L)
    (ℓ r : ℕ) (hℓr : ℓ+1≤r) (W : Finset (Site L)) (hW : W ⊆ spinLightConeBall b x ℓ)
    (O : SpinCutMatrix (Site L)) (hO : O ∈ spinCutAlgebra (W : Set _)) :
    let Q := hamiltonian L b K g
    let S := spinLightConeBall b x r
    let R := spinInteriorHamiltonian (bonds L b) S K g
    Q*O-O*Q ∈ spinCutAlgebra ((spinLightConeBall b x (ℓ+1)) : Set _) ∧
      Q*O-O*Q=R*O-O*R := by
  classical
  intro Q S R
  let J := cutTermMatrix (L:=L) (b:=b) K g
  let F i := J i*O-O*J i
  let T := spinLightConeBall b x (ℓ+1)
  let V := spinCutAlgebra (T : Set (Site L))
  have hv : O ∈ V := mono_spinAlg (fun _ hy => prefBall_mono b x (Nat.le_succ ℓ) (hW hy)) hO
  have hzero (i : CutTermLabel L b) (hi : Disjoint (cutTermSupport i) W) : F i=0 :=
    sub_eq_zero.mpr (commute_of_spinCutAlgebra_disjoint (Finset.disjoint_coe.mpr hi) (cutTerm_mem_support K g i) hO).eq
  have hformula : Q*O-O*Q=∑ i,F i := by
    change hamiltonian L b K g*O-O*hamiltonian L b K g=_
    rw [← tfim_all_labels,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [hformula]
  constructor
  · apply V.sum_mem; intro i _
    by_cases hi : Disjoint (cutTermSupport i) W
    · rw [hzero i hi]; exact V.zero_mem
    · have hT := tfim_incident_term_ball b x ℓ W hW i hi
      have hJ : J i ∈ V := mono_spinAlg (fun _ hy => hT hy) (cutTerm_mem_support K g i)
      exact V.sub_mem (V.mul_mem hJ hv) (V.mul_mem hv hJ)
  · have hr : R*O-O*R = ∑ i ∈ cutActiveLabels b S,F i := by
      change spinInteriorHamiltonian _ _ _ _*O-O*spinInteriorHamiltonian _ _ _ _=_
      rw [← activeHamiltonian_eq_interior]
      simp only [spinActiveHamiltonian,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib,F,J]
    rw [hr]
    apply (Finset.sum_subset (Finset.subset_univ (cutActiveLabels b S)) ?_).symm
    intro i _ hi
    apply hzero
    by_contra hd
    apply hi
    exact activeLabel_of_support b S i ((tfim_incident_term_ball b x ℓ W hW i hd).trans (prefBall_mono b x hℓr))

/-- A screen with local Hamiltonian and local input belongs to exactly the
same spin subalgebra, for every frequency scale. -/
theorem modularSechScreen_mem_spinAlg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set ι) (Q A : SpinCutMatrix ι) (hQ : Q ∈ spinCutAlgebra S) (hA : A ∈ spinCutAlgebra S)
    (s : ℝ) : modularSechScreen Q A s ∈ spinCutAlgebra S := by
  let V := (spinCutAlgebra S).toSubmodule.restrictScalars ℝ
  let f (v : ℝ) : V := ⟨gaussianParentTimeWeight v • heisenbergTime Q A (s*v),
    V.smul_mem (gaussianParentTimeWeight v) (heisenbergTime_mem_spinCutAlgebra S hQ hA (s*v))⟩
  have hi : (∫ v : ℝ, gaussianParentTimeWeight v • heisenbergTime Q A (s*v)) ∈ V := by
    have he : (∫ v : ℝ, gaussianParentTimeWeight v • heisenbergTime Q A (s*v)) = V.subtypeₗᵢ (∫ v : ℝ, f v) :=
      V.subtypeₗᵢ.integral_comp_comm f
    rw [he]; exact (∫ v : ℝ, f v).property
  rw [modularSechScreen,two_smul]
  exact (spinCutAlgebra S).add_mem hi hi

/-- The truncated source in the exponential estimate is a genuinely
interior operator, as opposed to one with merely small exterior commutators. -/
theorem entropyPartnerLeftSource_mem_spinAlg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set ι) {Q O : SpinCutMatrix ι} (hH : Q.IsHermitian)
    (hQ : Q ∈ spinCutAlgebra S) (hO : O ∈ spinCutAlgebra S) :
    entropyPartnerLeftSource hH O ∈ spinCutAlgebra S := by
  let V := spinCutAlgebra S
  let M := V.toSubmodule.restrictScalars ℝ
  let A := Q*O-O*Q
  have hA : A ∈ V := V.sub_mem (V.mul_mem hQ hO) (V.mul_mem hO hQ)
  let f (s : ℝ) : M := ⟨modularSechScreen Q (modularSechScreen Q A s) s,
    modularSechScreen_mem_spinAlg S Q _ hQ (modularSechScreen_mem_spinAlg S Q A hQ hA s) s⟩
  have hi : (∫ s : ℝ in (0:ℝ)..1, modularSechScreen Q (modularSechScreen Q A s) s) ∈ M := by
    have he : (∫ s : ℝ in (0:ℝ)..1, modularSechScreen Q (modularSechScreen Q A s) s) =
        M.subtypeₗᵢ (∫ s : ℝ in (0:ℝ)..1, f s) := M.subtypeₗᵢ.intervalIntegral_comp_comm f
    rw [he]; exact (∫ s : ℝ in (0:ℝ)..1, f s).property
  rw [entropyPartnerLeftSource_eq_tanh,modularTanh_realTime_commutator hH]
  exact V.smul_mem (V.sub_mem hO (V.smul_mem hi _)) _

/-- Exponentially accurate truncation of the original m_L. The prefactor
is polynomial in the volume of the source neighborhood, with no whole-system
volume or Gibbs condition number. -/
theorem tfim_entropyPartnerLeftSource_cut_exp (L : ℕ) (b : Boundary) (K g : ℝ) (x : Site L)
    (ℓ r : ℕ) (hℓr : ℓ+1≤r) (W : Finset (Site L)) (hW : W ⊆ spinLightConeBall b x ℓ)
    (O : SpinCutMatrix (Site L)) (hO : O ∈ spinCutAlgebra (W : Set _)) :
    let M := max |K| |g|
    let ν := 1+20*M*Real.exp 1
    let θ := Real.pi/(Real.pi+ν)
    let T := spinLightConeBall b x (ℓ+1)
    let H := hamiltonian_isHermitian L b K g
    let R := isHermitian_spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
    ‖entropyPartnerLeftSource H O - entropyPartnerLeftSource R O‖ ≤
      (sechExpMoment (θ*ν))^2*(2+10*(T.card:ℝ)*M)*(5*(W.card:ℝ)*M*‖O‖)*
        Real.exp (-θ*((r:ℝ)-1-((ℓ+1:ℕ):ℝ))) := by
  intro M ν θ T H R
  let Q := hamiltonian L b K g
  let Q' := spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g
  let A := Q*O-O*Q
  let D := (2+10*(T.card:ℝ)*M)*‖A‖
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left _ _)
  have hD : 0≤D := by dsimp [D]; positivity
  have hν : 0≤ν := by dsimp [ν]; positivity
  have hden := add_pos_of_pos_of_nonneg Real.pi_pos hν
  have hθ : 0≤θ := (div_pos Real.pi_pos hden).le
  have hle : θ≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hv : θ*ν<2*Real.pi := by
    change Real.pi/(Real.pi+ν)*ν<_
    rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
    nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le hν]
  obtain ⟨hA,hA'⟩ := tfim_commutator_supported_and_cut L b K g x ℓ r hℓr W hW O hO
  have ht (u : ℝ) : ‖heisenbergTime Q A u-heisenbergTime Q' (Q'*O-O*Q') u‖ ≤ D*min 1
      (Real.exp (-((r:ℝ)-1-((ℓ+1:ℕ):ℝ))+ν*|u|)) := by
    rw [show Q'*O-O*Q'=A from hA'.symm]
    exact tfim_region_realTimeCut_ball L b K g x (ℓ+1) r hℓr T (fun _ h => h) A hA u
  have hh := entropyPartnerLeftSource_cut H R O O hD hν hθ hle hv ht
  rw [sub_self,norm_zero,zero_add] at hh
  apply hh.trans
  have hb : ‖A‖ ≤ 10*(W.card:ℝ)*M*‖O‖ := tfim_local_commutator_norm L b K g W O hO
  dsimp only [D]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (sq_nonneg _)) (Real.exp_pos _).le)
    (by norm_num : 0≤(2:ℝ))).trans_eq
  ring

end TFIMCKG
