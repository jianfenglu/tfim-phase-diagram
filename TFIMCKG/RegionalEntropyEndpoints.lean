module
public import TFIMCKG.TFIMKrausMomentApplications
public import TFIMCKG.RegionalScaleClock

/-! Simultaneous physical bounds for both sides of the actual entropy pair,
at arbitrary filter times and Hilbert--Schmidt inputs. No Kraus index is
fixed before the constants are chosen. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra BigOperators

def regionalEntropyHSBound {L : ℕ} (b : Boundary) (x : Site L) (K g : ℝ) (p : ℕ) (skew : Bool)
    {ι : Type*} [Fintype ι] (A : ι→SpinCutMatrix (Site L)) (Z t : ℝ) : Prop :=
  let H := hamiltonian_isHermitian L b K g
  let R := entropyGibbsFourthUnit (hamiltonian L b K g) H
  let F j := entropyModularFilter H (A j) t
  (∀ Y, ∑ j,entropyTransportHSquared (entropyWeightedComm R (F j) Y) ≤ 4*Z^2*entropyTransportHSquared Y) ∧
  ∀ r : ℕ, ∃ P : ι→SpinCutMatrix (Site L), (∀ j,P j∈spinCutAlgebra ((spinLightConeBall b x r) : Set _)) ∧
    ∀ Y,(1+(r:ℝ))^(2*p)*(∑ j,entropyTransportHSquared
      (partnerSignedAction skew (P j) Y - entropyWeightedComm R (F j) Y)) ≤ 4*Z^2*entropyTransportHSquared Y

/-- The moment budget from the unfiltered C-partner estimate. -/
def regionalCBudget (p : ℕ) (K g c A G₀ V₀ W D o : ℝ) (ℓ s : ℕ) : ℝ :=
  let U := (1/2+(5/4:ℝ)*(2*(ℓ:ℝ)+1)^2*(max |K| |g|))*(o+D*Real.exp (-c*(ℓ:ℝ))) +
    A*D*Real.exp (-(c/2)*(ℓ:ℝ))
  let G := G₀*(D+o)
  (1+8*((s:ℝ)+1))^p*U+W*Real.sqrt (U*(G+(U+G)*V₀))

set_option maxHeartbeats 2500000 in
/-- The simultaneous physical H/C filtered action estimates at the
regional clock of Appendix A, with arbitrary times on the two filters.
Only raw (undressed) residual approximation is needed. -/
theorem tfimRegional_filtered_entropy_endpoints (K g c clock : ℝ) (hc : 0<c) (p : ℕ) :
    ∃ θ C H₀ A G₀ V₀ W : ℝ, 0<θ ∧ 0≤C ∧ 0≤H₀ ∧ 0≤A ∧ 0≤G₀ ∧ 0≤V₀ ∧ 0≤W ∧
    ∀ (L : ℕ) (b : Boundary) (x : Site L) (r ℓ : ℕ) (D : ℝ), 0≤D →
    ∀ (O : SpinCutMatrix (Site L)) (P : ℕ→SpinCutMatrix (Site L)), O.IsHermitian →
    (∀ k, ℓ≤k → P k∈spinCutAlgebra ((spinLightConeBall b x k) : Set _)) →
    (∀ k, ℓ≤k → ‖O-P k‖≤D*Real.exp (-c*(k:ℝ))) →
    let s := max ℓ (regionalClockRadius θ clock r)
    let t := Real.exp (clock*(1+(r:ℝ))^4)
    let B := spinLightConeBall b x r
    let H := tfimRegionalH L b K g B t (Real.exp_pos _).le
    let T := tfimRegionalC L b K g B t (Real.exp_pos _).le O
    ∀ u v : ℝ,
      regionalEntropyHSBound b x K g p false H (C*(1+|u|)^p*((1+4*((s:ℝ)+1))^(p+6)+H₀)) u ∧
      regionalEntropyHSBound b x K g p true T (C*(1+|v|)^p*
        regionalCBudget (p+6) K g c A G₀ V₀ W D ‖O‖ ℓ s) v := by
  obtain ⟨θH,H₀,hH,hH₀,h_m⟩ := tfimRegional_H_moment K g (p+6)
  obtain ⟨θC,A,G₀,V₀,W,hC,hA,hG,hV,hW,c_m⟩ := tfimRegional_C_moment K g c hc (p+6)
  obtain ⟨C,hC₀,f_m⟩ := tfim_filtered_weighted_HS_moment_uniform.{0} K g p
  let θ := min θH θC
  have hθ : 0<θ := lt_min hH hC
  refine ⟨θ,C,H₀,A,G₀,V₀,W,hθ,hC₀,hH₀,hA,hG,hV,hW,?_⟩
  intro L b x r ℓ D hD O P hO hP hE s t B H T u v
  have ht : 0≤t := (Real.exp_pos _).le
  let hQ := hamiltonian_isHermitian L b K g
  let R := entropyGibbsFourthUnit (hamiltonian L b K g) hQ
  let Γ := entropyCanonicalKraus (tfimRegionalSemigroupCP L b K g B t ht).toLinearMap
  obtain ⟨hr,_,hj⟩ := regionalClockRadius_controls θ clock hθ r
  have hsmall : regionalClockRadius θ clock r ≤ s := le_max_right .. 
  have hB : B⊆spinLightConeBall b x s := by
    intro y hy
    exact (mem_spinLightConeBall_iff_dist b x y s).mpr (((mem_spinLightConeBall_iff_dist b x y r).mp hy).trans_le (hr.trans hsmall))
  have hκ (β : ℝ) (hb : θ≤β) : t*(B.card:ℝ)≤Real.exp (β*(s:ℝ)) := by
    apply (hj L b x).trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul hb (by exact_mod_cast hsmall) (Nat.cast_nonneg _) (hθ.le.trans hb)
  have hH' := h_m L b x B s hB t ht (hκ θH (min_le_left ..))
  have hC' := c_m L b x B ℓ s (le_max_left ..) hB t ht (hκ θC (min_le_right ..)) D hD O P hP hE
  have hh (j) : partnerSignedAdjoint false (H j) := (entropyHermitianKrausList_isHermitian R Γ j).eq
  have ht' (j) : partnerSignedAdjoint true (T j) :=
    entropyTransportPartner_conjTranspose (entropyPartnerFilter_isHermitian hQ hO) (entropyHermitianKrausList_isHermitian R Γ j)
  exact ⟨f_m L b x false H _ hh hH' u,f_m L b x true T _ ht' hC' v⟩

end TFIMCKG
