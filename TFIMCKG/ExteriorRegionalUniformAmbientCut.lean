module
public import TFIMCKG.ExteriorUniformCollarClock

/-! Common-collar cut fee for the original observable semigroup, with
uniform constants over compact coupling boxes and arbitrary idle spaces. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator
universe uAnc

theorem exterior_regional_uniform_ambient_cut (M : ℝ) (hM : 0≤M) :
    ∃ C c : ℝ,0≤C ∧ 0<c ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (B S : Finset (Site L)) (r : ℕ),0<r →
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
  let D := 2*(2+10*M)
  let ν := 1+20*M*Real.exp 1
  have hD : 0≤D := by unfold D; positivity
  have hν : 0≤ν := by unfold ν; positivity
  obtain ⟨c,C,hc,_,hC,hh⟩ := gaussian_generator_sensitivity.{uAnc,0} D ν hD hν
  refine ⟨3*C*Real.exp c,c,by positivity,hc,?_⟩
  intro K g hKg L b B S r hr hS m _ _ _ E hE V hV hfar hQ hR p G H
  have hp (i : B×Fin 3) : (p i).IsHermitian :=
    physicalEmbedding_hermitian E (pauliProposals_isHermitian L _)
  have hn (i : B×Fin 3) : ‖p i‖≤1 := by
    change ‖E (pauliProposals L (i.1.1,i.2))‖≤1
    rw [NonUnitalStarAlgHom.norm_map E hE]
    exact norm_pauliProposals_spectral_le ..
  have ht (i : B×Fin 3) (t : ℝ) : ‖heisenbergTime (E (hamiltonian L b K g)+V) (p i) t-
      heisenbergTime (E (spinInteriorHamiltonian (bonds L b) S K g)) (p i) t‖ ≤
      D*min 1 (Real.exp (-((r:ℝ)-1)+ν*|t|)) := by
    apply (exterior_common_collar_pauli_clock b K g S i.1.1 r hr (hS i.1.1 i.1.2) E hE V hV
      (hfar i.1.1 i.1.2) i.2 t).trans
    have h0 : 0≤max |K| |g| := (abs_nonneg K).trans (le_max_left ..)
    apply exterior_increase_history_bound (D:=2*(2+10*max |K| |g|))
      (v:=1+20*(max |K| |g|)*Real.exp 1) (by positivity)
    · unfold D; linarith only [hKg]
    · unfold ν
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hKg (by norm_num)) (Real.exp_pos 1).le)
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

theorem exterior_regional_quartic_collar_price (c A : ℝ) (hc : 0<c) (hA : 0≤A) :
    ∃ n : ℕ,1≤n ∧ ∀ (R w : ℕ),n*(1+R)^4≤w →
      Real.exp (A*(1+(R:ℝ))^4)*(2*(R:ℝ)+1)^2*Real.exp (-c*(w:ℝ))≤
        9*Real.exp (-(R:ℝ)) := by
  obtain ⟨m,hm⟩ := exists_nat_ge ((A+3)/c)
  let n := max m 1
  have hn : (A+3)/c≤n := hm.trans (by exact_mod_cast le_max_left m 1)
  refine ⟨n,le_max_right _ _,?_⟩
  intro R w hw
  let r : ℝ := R
  have hr : 0≤r := by unfold r; positivity
  have hfee : A+3≤c*(n:ℝ) := by
    have h := (div_le_iff₀ hc).mp hn
    rwa [mul_comm] at h
  have hw' : (n:ℝ)*(1+r)^4≤(w:ℝ) := by unfold r; exact_mod_cast hw
  have hp : r≤(1+r)^4 := (by linarith : r≤1+r).trans (le_self_pow₀ (by linarith) (by decide))
  have hx : A*(1+r)^4+2*r-c*(w:ℝ)≤-r := by
    have hh := mul_le_mul_of_nonneg_right hfee (pow_nonneg (by linarith : 0≤1+r) 4)
    have hz := mul_le_mul_of_nonneg_left hw' hc.le
    nlinarith only [hh,hz,hp]
  have hB : (2*r+1)^2≤9*Real.exp (2*r) := by
    calc
      _ ≤ (3*(1+r))^2 := by apply pow_le_pow_left₀ (by positivity); linarith
      _ ≤ (3*Real.exp r)^2 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith only [Real.add_one_le_exp r]
      _ = _ := by rw [show 2*r=r+r by ring,Real.exp_add];ring
  calc
    _ ≤ Real.exp (A*(1+r)^4)*(9*Real.exp (2*r))*Real.exp (-c*(w:ℝ)) := by gcongr
    _ = 9*Real.exp (A*(1+r)^4+2*r-c*(w:ℝ)) := by
      rw [sub_eq_add_neg,neg_mul,Real.exp_add,Real.exp_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (by norm_num)

end TFIMCKG
