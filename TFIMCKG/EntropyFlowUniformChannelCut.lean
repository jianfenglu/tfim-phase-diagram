module
public import TFIMCKG.EntropyFlowUniformSiteCut
public import TFIMCKG.RegionalResidualLocality
import all TFIMCKG.RegionalRemoteDecay
import all TFIMCKG.RegionalSourceChannelCut

/-! Same physical proof as the fixed-coupling result, with the constants
chosen once on the coupling box. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder ComplexOrder CStarAlgebra Kronecker

theorem entropyFlow_uniform_regional_remote_exp (M : ℝ) (hM : 0≤M) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (B : Finset (Site L))
    (r : ℕ), 0 < r → ∀ (T : Set (Site L)),
      (∀ x ∈ B, Disjoint T (spinLightConeBall b x r : Set (Site L))) →
    ∀ (X : SpinCutMatrix (Site L)), X ∈ spinCutAlgebra T → ∀ (t : ℝ) (ht : 0 ≤ t),
    ‖X - tfimRegionalSemigroupCP L b K g B t ht X‖ ≤
      t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))*‖X‖ := by
  obtain ⟨θ,C,hθ,hle,hC,h⟩ := entropyFlow_tfimSite_generator_uniform_cut M hM
  refine ⟨θ,C,hθ,hle,hC,?_⟩
  intro K g hKg L b B r hr T hd X hX t ht
  let p := fun a : B × Fin 3 => pauliProposals L (a.1.1,a.2)
  let H := hamiltonian_isHermitian L b K g
  let q (x : B) := fun a : Fin 3 => pauliProposals L (x.1,a)
  have hsum : gaussianHeisenberg H p X = ∑ x : B, gaussianHeisenberg H (q x) X := by
    rw [gaussianHeisenberg_eq_sum_proposals H p X, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => (gaussianHeisenberg_eq_sum_proposals H (q x) X).symm
  have hnorm : ‖gaussianHeisenberg H p X‖ ≤ (B.card:ℝ)*(C*Real.exp (-θ*((r:ℝ)-1))*‖X‖) := by
    rw [hsum]
    apply (norm_sum_le _ _).trans
    have hf (x : B) := remoteSite L b x.1 r hr T (hd x.1 x.2) X hX (h K g hKg L b x.1 r hr)
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun x _ => hf x)
  exact (gaussianRegionalSemigroup_remote_action H p (fun _ => pauliProposals_isHermitian L _) t ht X).trans
    ((mul_le_mul_of_nonneg_left hnorm ht).trans_eq (by ring))


set_option maxHeartbeats 1000000 in
theorem entropyFlow_uniform_localized_dual_columns (M : ℝ) (hM : 0≤M) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (B S : Finset (Site L))
      (r : ℕ), 0 < r → (∀ x ∈ B, spinLightConeBall b x r ⊆ S) → ∀ (t : ℝ) (ht : 0 ≤ t),
    let Φ := tfimRegionalSemigroupCP L b K g B t ht
    let Γ := entropyCanonicalKraus Φ.toLinearMap
    let Ω := (gibbsSqrt_posDef (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)).isUnit.unit
    let E := regionalMatrixReindex (spinRegisterSplit S)
    let ε := t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))
    ∃ A D : SpinConfig (Site L) × SpinConfig (Site L) → SpinCutMatrix S,
      ‖regionalKrausColumn (fun a => Γ a - E.symm (A a ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))))‖ ≤ Real.sqrt (2*ε) ∧
      ‖regionalKrausColumn (fun a => entropyKrausDual Ω (Γ a) - E.symm (D a ⊗ₖ (1 : SpinCutMatrix (SpinOutside S))))‖ ≤ Real.sqrt (2*ε) := by
  obtain ⟨θ,C,hθ,hle,hC,hp⟩ := entropyFlow_uniform_regional_remote_exp M hM
  refine ⟨θ,C,hθ,hle,hC,?_⟩
  intro K g hKg L b B S r hr hS t ht
  let Q := hamiltonian L b K g
  let H : Q.IsHermitian := hamiltonian_isHermitian L b K g
  let p := fun a : B × Fin 3 => pauliProposals L (a.1.1,a.2)
  let Φ := tfimRegionalSemigroupCP L b K g B t ht
  let Γ := entropyCanonicalKraus Φ.toLinearMap
  let Ω := (gibbsSqrt_posDef Q H).isUnit.unit
  let e := spinRegisterSplit S
  let E := regionalMatrixReindex e
  let ε := t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))
  have hfix (u : ↥(unitary (SpinCutMatrix (SpinOutside S)))) :
      let v := E.symm ((1 : SpinCutMatrix S) ⊗ₖ (u : SpinCutMatrix (SpinOutside S)))
      ‖v-Φ v‖ ≤ ε := by
    let w := (1 : SpinCutMatrix S) ⊗ₖ (u : SpinCutMatrix (SpinOutside S))
    let v := E.symm w
    have hm : v ∈ spinCutAlgebra ((↑S : Set (Site L))ᶜ) := spinEmbedExterior_mem S _
    have hd (x : Site L) (hx : x ∈ B) : Disjoint (↑S : Set (Site L))ᶜ
        (spinLightConeBall b x r : Set (Site L)) :=
      Set.disjoint_left.mpr fun _ hout hin => hout (hS x hx hin)
    have hh := hp K g hKg L b B r hr _ hd v hm t ht
    have hv : E v = w := E.apply_symm_apply w
    have hw : ‖w‖ = 1 := by
      let wu : ↥(unitary (Matrix (SpinConfig S × SpinConfig (SpinOutside S)) (SpinConfig S × SpinConfig (SpinOutside S)) ℂ)) := ⟨w, Matrix.kronecker_mem_unitary (one_mem (unitary _)) u.2⟩
      exact CStarRing.norm_coe_unitary wu
    have hnorm : ‖v‖ = 1 := by
      calc
        _ = ‖E v‖ := (norm_regionalMatrixReindex e v).symm
        _ = 1 := hv ▸ hw
    rw [hnorm,mul_one] at hh
    exact hh
  have hΩ : (Ω : SpinCutMatrix (Site L)) = gibbsSqrt Q H := IsUnit.unit_spec _
  have hH : ((Ω : SpinCutMatrix (Site L))).IsHermitian := hΩ ▸ (gibbsSqrt_posDef Q H).isHermitian
  have hΓ := entropyCanonicalKraus_of_unital_cp Φ
    (gaussianRegionalSemigroupCP_unital H p (fun _ => pauliProposals_isHermitian L _) t ht)
  have hΦ (X) : Φ X = entropyKrausChannel Γ X := hΓ.1 X
  have hk (X Y : SpinCutMatrix (Site L)) : entropyKrausKMS Ω X (entropyKrausChannel Γ Y) =
      entropyKrausKMS Ω (entropyKrausChannel Γ X) Y := by
    rw [← hΦ, ← hΦ, hΩ]
    exact gaussianRegionalSemigroupCP_kms H p (fun _ => pauliProposals_isHermitian L _) t ht X Y
  have hd (X) := entropyKrausChannel_eq_dual_of_kms_symmetric Ω hH Γ hk X
  have hu := entropyKrausDual_complete_of_kms_symmetric Ω hH Γ hk hΓ.2
  obtain ⟨A,hA⟩ := regionalKraus_exists_split_column e Γ hΓ.2 ε (fun u => by
    dsimp only; rw [← hΦ]; exact hfix u)
  obtain ⟨D,hD⟩ := regionalKraus_exists_split_column e _ hu ε (fun u => by
    dsimp only; rw [← hd, ← hΦ]; exact hfix u)
  exact ⟨A,D,hA,hD⟩


set_option maxHeartbeats 1200000 in
theorem entropyFlow_uniform_contractive_channel_cut (M : ℝ) (hM : 0≤M) :
    ∃ θ C : ℝ, 0<θ ∧ 0≤C ∧ ∀ (K g : ℝ),max |K| |g|≤M → ∀ (L : ℕ) (b : Boundary) (B S : Finset (Site L))
      (r : ℕ), 0<r → (∀y∈B,spinLightConeBall b y r⊆S) → ∀ (t : ℝ) (ht : 0≤t),
    let Φ := tfimRegionalSemigroupCP L b K g B t ht
    let δ := Real.sqrt (2*(t*(B.card:ℝ)*C*Real.exp (-θ*((r:ℝ)-1))))
    ∃ Δ : SpinConfig (Site L)×SpinConfig (Site L)→SpinCutMatrix (Site L),
      (∀i,Δ i∈spinCutAlgebra (S : Set (Site L))) ∧
      (∀X,‖entropyKrausChannel Δ X‖≤‖X‖) ∧
      (∀X, X∈spinCutAlgebra (S : Set (Site L)) → entropyKrausChannel Δ X∈spinCutAlgebra (S : Set (Site L))) ∧
      ∀X,‖Φ X-entropyKrausChannel Δ X‖≤4*δ*‖X‖ := by
  obtain ⟨θ,C,hθ,_,hC,h⟩ := entropyFlow_uniform_localized_dual_columns M hM
  refine ⟨θ,C,hθ,hC,?_⟩
  intro K g hKg L b B S r hr hs t ht Φ δ
  let Γ := entropyCanonicalKraus Φ.toLinearMap
  let p (i : B×Fin 3) := pauliProposals L (i.1.1,i.2)
  have hc := entropyCanonicalKraus_of_unital_cp Φ
    (gaussianRegionalSemigroupCP_unital (hamiltonian_isHermitian L b K g) p (fun _=>pauliProposals_isHermitian L _) t ht)
  have hΓ : ‖regionalKrausColumn Γ‖=1 := by
    have hsq := Matrix.l2_opNorm_conjTranspose_mul_self (regionalKrausColumn Γ)
    rw [cutColGram,hc.2,norm_one] at hsq
    nlinarith [norm_nonneg (regionalKrausColumn Γ)]
  obtain ⟨A,_,ha,_⟩  := h K g hKg L b B S r hr hs t ht
  let P j := spinEmbedInterior S (A j)
  have herr : ‖regionalKrausColumn Γ-regionalKrausColumn P‖≤δ := ha
  let k : ℂ := ((1+δ)⁻¹:ℝ)
  let T j := k • P j
  obtain ⟨hT,hD⟩ := radial Γ P δ hΓ herr
  have ht₀ : ‖regionalKrausColumn T‖≤1 := hT
  have ht' (j) : T j∈spinCutAlgebra (S : Set (Site L)) :=
    (spinCutAlgebra _).smul_mem (spinEmbedInterior_mem S _) _
  have hδ := (norm_nonneg _).trans herr
  refine ⟨T,ht',?_,?_,?_⟩
  · intro X
    exact (regionalStinespring_norm_le T X).trans (mul_le_of_le_one_left (norm_nonneg _)
      (by simpa using pow_le_pow_left₀ (norm_nonneg _) ht₀ 2))
  · intro X hX
    exact (spinCutAlgebra _).sum_mem fun j _ => (spinCutAlgebra _).mul_mem
      ((spinCutAlgebra _).mul_mem (spinCutAdjoint_mem (ht' j)) hX) (ht' j)
  · intro X
    rw [hc.1]
    apply (regionalStinespring_diff Γ T X).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change (‖regionalKrausColumn Γ‖+‖regionalKrausColumn T‖)*‖regionalKrausColumn Γ-regionalKrausColumn T‖≤_
    rw [hΓ]
    calc
      _ ≤ (1+1)*(2*δ) := mul_le_mul (add_le_add_right ht₀ 1) hD (norm_nonneg _) (by norm_num)
      _ = 4*δ := by ring


end TFIMCKG
