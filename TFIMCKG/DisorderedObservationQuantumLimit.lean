module
public import TFIMCKG.DisorderedObservationPhysicalReadout
public import TFIMCKG.DisorderedSafeSiteUniformMesh
/-! Translate the actual finite-mesh signed path comparison into the
quantum trace test. The limit is taken on the cofinal divisible meshes;
there is no limit of the varying bounded path test itself. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace Filter
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator Kronecker Topology

variable {L : ℕ}

theorem disorderedRegister_reindex_interior (U : Finset (Site L)) (A : SpinCutMatrix U) :
    exteriorRegisterReindex (disorderedMeshRegister U) (spinEmbedInterior U A) =
      (1 : SpinCutMatrix (SpinOutside U))⊗ₖA := by
  ext x y
  rw [exteriorRegisterReindex_apply,spinEmbedInterior_entries,Matrix.kronecker_apply,Matrix.kronecker_apply]
  have hp (z : SpinConfig (SpinOutside U)×SpinConfig U) :
      spinRegisterSplit U ((disorderedMeshRegister U).symm z)=(z.2,z.1) := by
    simp [disorderedMeshRegister,Equiv.prodComm,Prod.swap]
  rw [hp,hp]
  exact mul_comm _ _

def disorderedNestedObservation (U : Finset (Site L)) (P : Finset U)
    (O : SpinCutMatrix (SpinOutside P)) : SpinCutMatrix (Site L) :=
  spinEmbedInterior U (spinEmbedExterior P O)

theorem disorderedNestedMarkTraceMesh_tendsto (bnd : Boundary) (U : Finset (Site L)) (P : Finset U)
    (K g : ℝ) (V : SpinCutMatrix (SpinOutside U)) (O : SpinCutMatrix (SpinOutside P)) :
    Tendsto (disorderedPhysicalNestedMarkTraceMesh bnd U P K g V O) atTop
      (𝓝 ((disorderedNestedObservation U P O) *
        exp (-(hamiltonian L bnd K g+spinEmbedExterior U V))).trace) := by
  let X := ((1 : SpinCutMatrix (SpinOutside U))⊗ₖspinEmbedExterior P O)
  have hc : Continuous (fun A : Matrix (SpinConfig (SpinOutside U) × SpinConfig U)
      (SpinConfig (SpinOutside U) × SpinConfig U) ℂ => (X*A).trace) :=
    (continuous_const.mul continuous_id).matrix_trace
  have h := hc.continuousAt.tendsto.comp
    (tendsto_lieTrotter_exp (Matrix.blockDiagonal (disorderedMeshDiagonal bnd U K g V))
      ((1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g))
  change Tendsto (disorderedPhysicalNestedMarkTraceMesh bnd U P K g V O) atTop
    (𝓝 (X * exp (Matrix.blockDiagonal (disorderedMeshDiagonal bnd U K g V)+
      (1:SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g)).trace) at h
  rw [←disorderedMeshPhysical_exponent,←exteriorRegisterReindex_exp] at h
  have hx : X=exteriorRegisterReindex (disorderedMeshRegister U) (disorderedNestedObservation U P O) :=
    (disorderedRegister_reindex_interior U (spinEmbedExterior P O)).symm
  rw [hx,←map_mul,exteriorRegisterReindex_trace] at h
  exact h

theorem disorderedNestedMarkTraceMesh_normalized_tendsto (b : Boundary) (U : Finset (Site L))
    (P : Finset U) (K g : ℝ) (V : SpinCutMatrix (SpinOutside U)) (O : SpinCutMatrix (SpinOutside P))
    (hV : (hamiltonian L b K g+spinEmbedExterior U V).IsHermitian) :
    Tendsto (fun M=>disorderedPhysicalNestedMarkTraceMesh b U P K g V O M /
        disorderedPhysicalTraceMesh b U K g V M) atTop
      (𝓝 ((disorderedNestedObservation U P O) *
        (gibbsDensity (hamiltonian L b K g+spinEmbedExterior U V) hV).matrix).trace) := by
  let Q := hamiltonian L b K g+spinEmbedExterior U V
  have hZ : (exp (-Q)).trace≠0 := by
    intro h
    have hp := partitionFunction_pos Q hV
    change 0<(exp (-Q)).trace.re at hp
    rw [h,Complex.zero_re] at hp
    exact (lt_irrefl _) hp
  have hh := (disorderedNestedMarkTraceMesh_tendsto b U P K g V O).div
    (disorderedPhysicalTraceMesh_tendsto b U K g V) hZ
  have hN :
      ((disorderedNestedObservation U P O)* (gibbsDensity Q hV).matrix).trace =
      ((disorderedNestedObservation U P O)*exp (-Q)).trace/(exp (-Q)).trace := by
    change ((disorderedNestedObservation U P O) * (((partitionFunction Q)⁻¹:ℝ):ℂ) •
      gibbsWeight Q).trace = _
    rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.ofReal_inv,
      ←gibbsWeight_trace Q hV]
    change ((exp (-Q)).trace)⁻¹ * _ = _
    rw [div_eq_mul_inv,mul_comm]
    rfl
  rw [hN]
  exact hh

theorem disorderedObservation_normalized_path_eq (b : Boundary) (U : Finset (Site L)) (P : Finset U)
    (hSep : ∀ e∈disorderedTouchedBonds b (disorderedObservationSites U P),e⊆U)
    (K g : ℝ) (hK : 0≤K) (hg : 0≤g) (V : SpinCutMatrix (SpinOutside U))
    (O : SpinCutMatrix (SpinOutside P)) (hO : ‖O‖≤1) (M : ℕ) :
    let f := disorderedObservationTest b U P K g (M:=M) O
    let Φ := disorderedPhysicalPathFunctional b U K g V M
    disorderedPhysicalNestedMarkTraceMesh b U P K g V O M/disorderedPhysicalTraceMesh b U K g V M =
      Φ (fun u=>(f u).re)+Complex.I*Φ (fun u=>(f u).im) := by
  intro f Φ
  rw [disorderedObservation_marked_path_eq b U P hSep K g hK hg V O hO M,Finset.sum_div]
  change (∑ w, (disorderedPhysicalPathMass b U K g V M w*f (disorderedTransposePath w))/
    disorderedPhysicalTraceMesh b U K g V M) = _
  let m := fun w=>disorderedPhysicalPathMass b U K g V M w/disorderedPhysicalTraceMesh b U K g V M
  have h (w : Fin (M+1)→SpinConfig U) :
      (disorderedPhysicalPathMass b U K g V M w*f (disorderedTransposePath w))/
        disorderedPhysicalTraceMesh b U K g V M =
        m w*((f (disorderedTransposePath w)).re:ℂ)+
        Complex.I*(m w*((f (disorderedTransposePath w)).im:ℂ)) := by
    let q := f (disorderedTransposePath w)
    change (disorderedPhysicalPathMass b U K g V M w*q)/
        disorderedPhysicalTraceMesh b U K g V M =
        m w*(q.re:ℂ)+Complex.I*(m w*(q.im:ℂ))
    conv_lhs => rw [←Complex.re_add_im q]
    unfold m
    ring
  simp_rw [h,Finset.sum_add_distrib,←Finset.mul_sum]
  rfl

/-- Exact supplement endpoint: the probability-independent signed path
estimate implies the arbitrary-observable quantum estimate. All path
and geometric assumptions remain explicit in the supplied mesh bill. -/
theorem disorderedObservation_quantum_of_mesh (b : Boundary) (U : Finset (Site L)) (P : Finset U)
    (D : Finset P) (hSep : ∀ e∈disorderedTouchedBonds b (disorderedObservationSites U P),e⊆U)
    (hD : ∀ e∈disorderedTouchedBonds b (disorderedObservationSites U P),∀ y : P,y.1.1∈e → y∈D)
    (K g : ℝ) (hK : 0≤K) (hg : 0≤g) (V₁ V₂ : SpinCutMatrix (SpinOutside U))
    (h₁ : (hamiltonian L b K g+spinEmbedExterior U V₁).IsHermitian)
    (h₂ : (hamiltonian L b K g+spinEmbedExterior U V₂).IsHermitian)
    (m : ℕ) (hm : 0<m) (B : ℝ)
    (hMesh : ∀ᶠ n : ℕ in atTop,
      let M := m*(n+1)-1
      let Δ := disorderedPhysicalPathFunctional b U K g V₁ M-disorderedPhysicalPathFunctional b U K g V₂ M
      ∀ f : (U→Fin (M+1)→Bool)→ℝ,
        disorderedSupported (D.image Subtype.val) f → (∀ u,|f u|≤1) → ‖Δ f‖≤B)
    (O : SpinCutMatrix (SpinOutside P)) (hO : ‖O‖≤1) :
    let ρ₁ := (gibbsDensity (hamiltonian L b K g+spinEmbedExterior U V₁) h₁).matrix
    let ρ₂ := (gibbsDensity (hamiltonian L b K g+spinEmbedExterior U V₂) h₂).matrix
    ‖(disorderedNestedObservation U P O*(ρ₁-ρ₂)).trace‖ ≤
      2*Real.exp (2*(K*((disorderedTouchedBonds b (disorderedObservationSites U P)).card:ℝ))+
        g*(Fintype.card (SpinOutside P):ℝ))*B := by
  intro ρ₁ ρ₂
  let C := Real.exp (2*(K*((disorderedTouchedBonds b (disorderedObservationSites U P)).card:ℝ))+
        g*(Fintype.card (SpinOutside P):ℝ))
  have hC : 0<C := Real.exp_pos _
  let N := fun n : ℕ=>m*(n+1)-1
  let ev (V : SpinCutMatrix (SpinOutside U)) (n : ℕ) :=
    disorderedPhysicalNestedMarkTraceMesh b U P K g V O (N n)/disorderedPhysicalTraceMesh b U K g V (N n)
  have hLim := (((disorderedNestedMarkTraceMesh_normalized_tendsto b U P K g V₁ O h₁).comp
    (disorderedMesh_divisible_tendsto m hm)).sub
    ((disorderedNestedMarkTraceMesh_normalized_tendsto b U P K g V₂ O h₂).comp
    (disorderedMesh_divisible_tendsto m hm))).norm
  rw [mul_sub,Matrix.trace_sub]
  apply le_of_tendsto hLim
  filter_upwards [hMesh] with n hn
  let Δ := disorderedPhysicalPathFunctional b U K g V₁ (N n)-
    disorderedPhysicalPathFunctional b U K g V₂ (N n)
  let f := disorderedObservationTest b U P K g (M:=N n) O
  let R := fun u=>(f u).re
  let I := fun u=>(f u).im
  have hf (u) : ‖f u‖≤C := disorderedObservation_test_bound b U P K g hK hg O hO u
  have hF (u v) (hh : ∀ x∈D.image Subtype.val,u x=v x) : f u=f v :=
    disorderedObservation_test_collar b U P D hSep hD K g O u v hh
  have hScale (H : (U→Fin (N n+1)→Bool)→ℝ)
      (hH : disorderedSupported (D.image Subtype.val) H) (hN : ∀ u,|H u|≤C) :
      ‖Δ H‖≤C*B := by
    let G := fun u=>H u/C
    have hGS : disorderedSupported (D.image Subtype.val) G := by
      intro u v hh
      simp only [G,hH u v hh]
    have hGN (u) : |G u|≤1 := by
      unfold G
      rw [abs_div,abs_of_pos hC]
      exact (div_le_one hC).2 (hN u)
    have hEq : H=C • G := by
      funext u
      change H u=C*(H u/C)
      field_simp
    rw [hEq,map_smul,norm_smul,Real.norm_of_nonneg hC.le]
    exact mul_le_mul_of_nonneg_left (hn G hGS hGN) hC.le
  have hR : ‖Δ R‖≤C*B := hScale R (fun u v h=>congrArg Complex.re (hF u v h))
    (fun u=>(Complex.abs_re_le_norm _).trans (hf u))
  have hI : ‖Δ I‖≤C*B := hScale I (fun u v h=>congrArg Complex.im (hF u v h))
    (fun u=>(Complex.abs_im_le_norm _).trans (hf u))
  change ‖ev V₁ n-ev V₂ n‖≤2*C*B
  have hEq : ev V₁ n-ev V₂ n=Δ R+Complex.I*Δ I := by
    unfold ev
    rw [disorderedObservation_normalized_path_eq b U P hSep K g hK hg V₁ O hO,
      disorderedObservation_normalized_path_eq b U P hSep K g hK hg V₂ O hO]
    change _ = (_-_) + Complex.I*(_-_)
    ring
  rw [hEq]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact (add_le_add hR hI).trans_eq (by ring)

end TFIMCKG
