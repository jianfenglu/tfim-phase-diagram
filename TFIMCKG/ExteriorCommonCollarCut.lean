module
public import TFIMCKG.ExteriorDoubledCutEnvelope
public import TFIMCKG.TFIMFarFieldPropagation
public import TFIMCKG.TFIMPartnerSourceCut
public import TFIMCKG.GaussianGeneratorSensitivity
public import TFIMCKG.SpinDoubledAlgebra

/-! The genuine common regional cut, including arbitrary Hermitian
exterior tilts and any idle amplification. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators

private theorem exterior_all_term_labels (L : ℕ) (b : Boundary) (K g : ℝ) :
    ∑ i : CutTermLabel L b, cutTermMatrix K g i = hamiltonian L b K g := by
  rw [hamiltonian_eq_spinCut_sum,Fintype.sum_sum_type]
  dsimp only [cutTermMatrix]
  rw [add_comm]; congr 1
  exact Finset.sum_attach _ _

private theorem exterior_activeLabel_of_support {L : ℕ} (b : Boundary) (S : Finset (Site L))
    (j : CutTermLabel L b) (hj : cutTermSupport j ⊆ S) : j ∈ cutActiveLabels b S := by
  cases j with
  | inl x => exact Finset.inl_mem_disjSum.mpr (hj (Finset.mem_singleton_self _))
  | inr e => exact Finset.inr_mem_disjSum.mpr (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨e.2,hj⟩))

/-- The omission of all terms outside a common collar commutes with
every observable in its buffered interior. -/
theorem exterior_common_collar_diff_commutes {L : ℕ} (b : Boundary) (K g : ℝ)
    (x : Site L) (r : ℕ) (S : Finset (Site L))
    (hS : spinLightConeBall b x (r+1) ⊆ S)
    (A : SpinCutMatrix (Site L)) (hA : A∈spinCutAlgebra (spinLightConeBall b x r : Set (Site L))) :
    Commute (spinInteriorHamiltonian (bonds L b) S K g-hamiltonian L b K g) A := by
  classical
  let W := spinLightConeBall b x r
  let J := cutTermMatrix (L:=L) (b:=b) K g
  let f i := J i*A-A*J i
  have hzero (i : CutTermLabel L b) (hi : i∉cutActiveLabels b S) : f i=0 := by
    have hd : Disjoint (cutTermSupport i) W := by
      by_contra! he
      exact hi (exterior_activeLabel_of_support b S i
        ((tfim_incident_term_ball b x r W le_rfl i he).trans hS))
    exact sub_eq_zero.mpr (commute_of_spinCutAlgebra_disjoint (Finset.disjoint_coe.mpr hd)
      (cutTerm_mem_support K g i) hA).eq
  have h := Finset.sum_subset (Finset.subset_univ (cutActiveLabels b S))
    (fun i _ hi=>hzero i hi)
  change (spinInteriorHamiltonian (bonds L b) S K g-hamiltonian L b K g)*A =
    A*(spinInteriorHamiltonian (bonds L b) S K g-hamiltonian L b K g)
  rw [←sub_eq_zero]
  have he : (∑ i∈cutActiveLabels b S,f i) - ∑ i,f i =
      (spinInteriorHamiltonian (bonds L b) S K g-hamiltonian L b K g)*A -
        A*(spinInteriorHamiltonian (bonds L b) S K g-hamiltonian L b K g) := by
    simp only [f,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum]
    change ((spinActiveHamiltonian (cutActiveLabels b S) J)*A-
      A*(spinActiveHamiltonian (cutActiveLabels b S) J)) -
      ((∑ i,J i)*A - A*(∑ i,J i))=_
    rw [activeHamiltonian_eq_interior,exterior_all_term_labels L b K g]
    noncomm_ring
  rw [←he,h,sub_self]

/-- Common-collar dynamics, not a sum of different cuts. The comparison is
uniform in the strength, spectrum and dimension of the exterior tilt. -/
theorem exterior_common_collar_pauli_clock {L : ℕ} (b : Boundary) (K g : ℝ)
    (S : Finset (Site L)) (x : Site L) (r : ℕ) (hr : 0<r)
    (hS : spinLightConeBall b x (r+1)⊆S)
    {n : Type*} [Fintype n] [DecidableEq n]
    (E : SpinCutMatrix (Site L)→⋆ₐ[ℂ] Matrix n n ℂ) (hE : Function.Injective E)
    (V : Matrix n n ℂ) (hV : V.IsHermitian)
    (hfar : ∀ A∈spinCutAlgebra (spinLightConeBall b x r : Set (Site L)), Commute V (E A))
    (a : Fin 3) (t : ℝ) :
    let M := max |K| |g|
    let Q := E (hamiltonian L b K g)+V
    let R := E (spinInteriorHamiltonian (bonds L b) S K g)
    let A := E (pauliProposals L (x,a))
    ‖heisenbergTime Q A t-heisenbergTime R A t‖≤
      (2*(2+10*M))*min 1 (Real.exp (-((r:ℝ)-1)+(1+20*M*Real.exp 1)*|t|)) := by
  intro M Q R A
  let H := hamiltonian L b K g
  let C := spinInteriorHamiltonian (bonds L b) S K g
  let W := E (C-H)
  have hW : W.IsHermitian := physicalEmbedding_hermitian E
    ((isHermitian_spinInteriorHamiltonian _ _ _ _).sub (hamiltonian_isHermitian L b K g))
  have hWC : ∀ T∈spinCutAlgebra (spinLightConeBall b x r : Set (Site L)), Commute W (E T) := by
    intro T hT
    exact (exterior_common_collar_diff_commutes b K g x r S hS T hT).map E
  have hEq : E (hamiltonian L b K g)+W=R := by
    change E H+E (C-H)=E C
    rw [←map_add]
    congr 1
    abel
  let A0 := E (heisenbergTime (spinInteriorHamiltonian (bonds L b) (spinLightConeBall b x r) K g)
    (pauliProposals L (x,a)) t)
  have h1 := tfim_tilted_pauliTime_cut_ball b K g x r hr E hE V hV hfar a t
  have h2 := tfim_tilted_pauliTime_cut_ball b K g x r hr E hE W hW hWC a t
  rw [hEq] at h2
  have ht := norm_sub_le_norm_sub_add_norm_sub (heisenbergTime Q A t) A0 (heisenbergTime R A t)
  rw [norm_sub_rev A0] at ht
  apply ht.trans ((add_le_add h1 h2).trans_eq _)
  ring

universe uAnc

/-- Lemma 5.1(i,ii), literal common-collar doubled generator and heat.
The tilt may include a joint idle system; no norm or spectral floor enters. -/
theorem exterior_common_collar_regional_parent (K g : ℝ) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧ ∀ (L : ℕ) (b : Boundary) (B S : Finset (Site L)) (r : ℕ),0<r →
      (∀ x∈B,spinLightConeBall b x (r+1)⊆S) →
      ∀ {m : Type uAnc} [Fintype m] [DecidableEq m] [Nonempty m]
        (E : SpinCutMatrix (Site L)→⋆ₐ[ℂ] Matrix m m ℂ), Function.Injective E →
      ∀ (V : Matrix m m ℂ) (hV : V.IsHermitian),
      (∀ x∈B,∀T∈spinCutAlgebra (spinLightConeBall b x r : Set (Site L)),Commute V (E T)) →
      let hQ := (physicalEmbedding_hermitian E (hamiltonian_isHermitian L b K g)).add hV
      let hR := physicalEmbedding_hermitian E (isHermitian_spinInteriorHamiltonian (bonds L b) S K g)
      let p (i : B×Fin 3) := E (pauliProposals L (i.1.1,i.2))
      let G := (gaussianVectorGenerator hQ p).toContinuousLinearMap
      let H := (gaussianVectorGenerator hR p).toContinuousLinearMap
      ‖G-H‖≤(B.card:ℝ)*C*Real.exp (-c*(r:ℝ)) ∧
      ∀ t : ℝ,0≤t →‖exteriorDoubledHeatEuclidean hQ p t-exteriorDoubledHeatEuclidean hR p t‖≤
        t*(B.card:ℝ)*C*Real.exp (-c*(r:ℝ)) := by
  let M := max |K| |g|
  let D := 2*(2+10*M)
  let ν := 1+20*M*Real.exp 1
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left ..)
  have hD : 0≤D := by unfold D; positivity
  have hν : 0≤ν := by unfold ν; positivity
  obtain ⟨C,c,hC,hc,hh⟩ := exterior_doubled_cut_from_real_time.{uAnc,0} hD hν
  refine ⟨3*C,c,by positivity,hc,?_⟩
  intro L b B S r hr hS m _ _ _ E hE V hV hfar hQ hR p G H
  have hp (i : B×Fin 3) : (p i).IsHermitian := physicalEmbedding_hermitian E (pauliProposals_isHermitian L _)
  have hn (i : B×Fin 3) : ‖p i‖≤1 := by
    change ‖E (pauliProposals L (i.1.1,i.2))‖≤1
    rw [NonUnitalStarAlgHom.norm_map E hE]
    exact norm_pauliProposals_spectral_le ..
  have ht (i : B×Fin 3) (t : ℝ) : ‖heisenbergTime (E (hamiltonian L b K g)+V) (p i) t-
      heisenbergTime (E (spinInteriorHamiltonian (bonds L b) S K g)) (p i) t‖ ≤
      D*min 1 (Real.exp (-((r:ℝ)-1)+ν*|t|)) :=
    exterior_common_collar_pauli_clock b K g S i.1.1 r hr (hS i.1.1 i.1.2) E hE V hV
      (hfar i.1.1 i.1.2) i.2 t
  obtain ⟨h₀,h₁⟩ := hh hQ hR p hp hn r ht
  refine ⟨h₀.trans_eq ?_,fun t ht=> (h₁ t ht).trans_eq ?_⟩ <;>
    simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] <;> ring

/-- The observable-dynamics version of the common collar estimate holds
uniformly for every ambient amplified register. -/
theorem exterior_common_collar_regional_observables (K g : ℝ) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧ ∀ (L : ℕ) (b : Boundary) (B S : Finset (Site L)) (r : ℕ),0<r →
      (∀ x∈B,spinLightConeBall b x (r+1)⊆S) →
      ∀ {m : Type uAnc} [Fintype m] [DecidableEq m] [Nonempty m]
        (E : SpinCutMatrix (Site L)→⋆ₐ[ℂ] Matrix m m ℂ), Function.Injective E →
      ∀ (V : Matrix m m ℂ) (hV : V.IsHermitian),
      (∀ x∈B,∀T∈spinCutAlgebra (spinLightConeBall b x r : Set (Site L)),Commute V (E T)) →
      let hQ := (physicalEmbedding_hermitian E (hamiltonian_isHermitian L b K g)).add hV
      let hR := physicalEmbedding_hermitian E (isHermitian_spinInteriorHamiltonian (bonds L b) S K g)
      let p (i : B×Fin 3) := E (pauliProposals L (i.1.1,i.2))
      let G := (gaussianHeisenbergLinearMap hQ p).toContinuousLinearMap
      let H := (gaussianHeisenbergLinearMap hR p).toContinuousLinearMap
      ‖G-H‖≤(B.card:ℝ)*C*Real.exp (-c*(r:ℝ)) ∧
      ∀ t : ℝ,0≤t →‖NormedSpace.exp (t • G)-NormedSpace.exp (t • H)‖≤
        t*(B.card:ℝ)*C*Real.exp (-c*(r:ℝ)) := by
  let M := max |K| |g|
  let D := 2*(2+10*M)
  let ν := 1+20*M*Real.exp 1
  have hM : 0≤M := (abs_nonneg K).trans (le_max_left ..)
  have hD : 0≤D := by unfold D; positivity
  have hν : 0≤ν := by unfold ν; positivity
  obtain ⟨c,C,hc,_,hC,hh⟩ := gaussian_generator_sensitivity.{uAnc,0} D ν hD hν
  refine ⟨3*C*Real.exp c,c,by positivity,hc,?_⟩
  intro L b B S r hr hS m _ _ _ E hE V hV hfar hQ hR p G H
  have hp (i : B×Fin 3) : (p i).IsHermitian :=
    physicalEmbedding_hermitian E (pauliProposals_isHermitian L _)
  have hn (i : B×Fin 3) : ‖p i‖≤1 := by
    change ‖E (pauliProposals L (i.1.1,i.2))‖≤1
    rw [NonUnitalStarAlgHom.norm_map E hE]
    exact norm_pauliProposals_spectral_le ..
  have ht (i : B×Fin 3) (t : ℝ) : ‖heisenbergTime (E (hamiltonian L b K g)+V) (p i) t-
      heisenbergTime (E (spinInteriorHamiltonian (bonds L b) S K g)) (p i) t‖ ≤
      D*min 1 (Real.exp (-((r:ℝ)-1)+ν*|t|)) :=
    exterior_common_collar_pauli_clock b K g S i.1.1 r hr (hS i.1.1 i.1.2) E hE V hV
      (hfar i.1.1 i.1.2) i.2 t
  have hh₀ := hh hQ hR p hp hn ((r:ℝ)-1) (sub_nonneg.mpr (by exact_mod_cast hr)) ht
  have hh₁ : ‖G-H‖≤(B.card:ℝ)*(3*C*Real.exp c)*Real.exp (-c*(r:ℝ)) := by
    apply hh₀.trans_eq
    rw [show Real.exp (-c*((r:ℝ)-1))=Real.exp c*Real.exp (-c*(r:ℝ)) by
      rw [←Real.exp_add]
      congr 1
      ring]
    simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    ring
  refine ⟨hh₁,fun t ht=>?_⟩
  exact (gaussianRegionalSemigroup_cut_error hQ hR p p hp hp t ht).trans
    ((mul_le_mul_of_nonneg_left hh₁ ht).trans_eq (by ring))

def exteriorCommonCollar {L : ℕ} (b : Boundary) (B : Finset (Site L)) (r : ℕ) : Finset (Site L) :=
  B.biUnion (fun x=>spinLightConeBall b x (r+1))

theorem exterior_ball_subset_common_collar {L : ℕ} (b : Boundary) (B : Finset (Site L))
    (r : ℕ) (x : Site L) (hx : x∈B) :
    spinLightConeBall b x (r+1)⊆exteriorCommonCollar b B r :=
  fun _ hy=>Finset.mem_biUnion.mpr ⟨x,hx,hy⟩

/-- The cutoff parent really is in the doubled algebra of the common
collar; it is not merely an operator that nearly preserves the cut. -/
theorem exterior_common_collar_parent_support (L : ℕ) (b : Boundary) (K g : ℝ)
    (B S : Finset (Site L)) (hBS : B⊆S) :
    (-gaussianDoubledGenerator
      (isHermitian_spinInteriorHamiltonian (bonds L b) S K g)
      (fun i : B×Fin 3 => pauliProposals L (i.1.1,i.2))) ∈ spinDoubledAlgebra (S : Set (Site L)) := by
  apply neg_gaussianDoubledGenerator_mem_local _ (spinInterior_mem _ _ _ _)
  · exact fun a=>pauliProposals_isHermitian L (a.1.1,a.2)
  · rintro ⟨i,k⟩
    have hi := hBS i.2
    fin_cases k
    · exact pauliX_mem_spinCutAlgebra hi
    · exact pauliY_mem_spinCutAlgebra hi
    · exact pauliZ_mem_spinCutAlgebra hi

theorem exterior_exact_collar_cut_parent_support (L : ℕ) (b : Boundary) (K g : ℝ)
    (B : Finset (Site L)) (r : ℕ) :
    let S := exteriorCommonCollar b B r
    (-gaussianDoubledGenerator
      (isHermitian_spinInteriorHamiltonian (bonds L b) S K g)
      (fun i : B×Fin 3 => pauliProposals L (i.1.1,i.2))) ∈ spinDoubledAlgebra (S : Set (Site L)) :=
  exterior_common_collar_parent_support L b K g B _ (fun x hx=>
    exterior_ball_subset_common_collar b B r x hx (mem_spinLightConeBall_center b x (Nat.succ_pos r)))

end TFIMCKG
