module
public import TFIMCKG.DisorderedObservationPhysicalSplit
public import TFIMCKG.DisorderedPhysicalPathFunctional
public import TFIMCKG.ExteriorWeylBasis
/-! Literal arbitrary-observable readout on the original, partially
expanded, perturbed Gibbs Trotter transfer. The same path test is used
for every Hermitian perturbation on the original exterior C. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace Filter
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator Kronecker Topology

variable {L M : ℕ}

def disorderedObservationLocalWord (b : Boundary) (U : Finset (Site L)) (P : Finset U)
    (K g : ℝ) (w : Fin (M+1)→SpinConfig P) : SpinCutMatrix (SpinOutside P) :=
  ((List.finRange (M+1)).map (fun j=>disorderedPhysicalObservationTransfer g
    ((M:ℝ)+1)⁻¹ (disorderedObservationEnergy b U P K (w j)))).prod

def disorderedObservationTest (b : Boundary) (U : Finset (Site L)) (P : Finset U)
    (K g : ℝ) (O : SpinCutMatrix (SpinOutside P)) (u : U→Fin (M+1)→Bool) : ℂ :=
  let A := disorderedObservationLocalWord b U P K g (fun j x=>u x.1 j)
  (O*A).trace/A.trace

def disorderedPhysicalNestedMarkTraceMesh (b : Boundary) (U : Finset (Site L)) (P : Finset U)
    (K g : ℝ) (V : SpinCutMatrix (SpinOutside U)) (O : SpinCutMatrix (SpinOutside P))
    (M : ℕ) : ℂ :=
  let t := ((M:ℝ)+1)⁻¹
  let F := exp (t • Matrix.blockDiagonal (disorderedMeshDiagonal b U K g V)) *
      exp (t • ((1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g))
  (((1 : SpinCutMatrix (SpinOutside U))⊗ₖspinEmbedExterior P O)*F^(M+1)).trace

theorem disorderedObservation_test_bound (b : Boundary) (U : Finset (Site L)) (P : Finset U)
    (K g : ℝ) (hK : 0≤K) (hg : 0≤g) (O : SpinCutMatrix (SpinOutside P))
    (hO : ‖O‖≤1) (u : U→Fin (M+1)→Bool) :
    ‖disorderedObservationTest b U P K g O u‖≤Real.exp
      (2*(K*((disorderedTouchedBonds b (disorderedObservationSites U P)).card:ℝ))+
        g*(Fintype.card (SpinOutside P):ℝ)) := by
  exact (disorderedPhysicalObservation_ratio M g _ hg
    (fun j=>disorderedObservationEnergy b U P K (fun x=>u x.1 j))
    (fun j a=>disorderedObservationEnergy_abs b U P K hK (fun x=>u x.1 j) a)
    O (fun i j=>(exterior_spectral_entry_le O i j).trans hO)).2

theorem disorderedObservation_test_collar (b : Boundary) (U : Finset (Site L)) (P : Finset U)
    (D : Finset P) (hSep : ∀ e∈disorderedTouchedBonds b (disorderedObservationSites U P),e⊆U)
    (hD : ∀ e∈disorderedTouchedBonds b (disorderedObservationSites U P),∀ y : P,y.1.1∈e → y∈D)
    (K g : ℝ) (O : SpinCutMatrix (SpinOutside P)) (u v : U→Fin (M+1)→Bool)
    (h : ∀ x∈D.image Subtype.val,u x=v x) :
    disorderedObservationTest b U P K g O u=disorderedObservationTest b U P K g O v := by
  unfold disorderedObservationTest
  have hEq : disorderedObservationLocalWord b U P K g (fun j x=>u x.1 j)=
      disorderedObservationLocalWord b U P K g (fun j x=>v x.1 j) := by
    unfold disorderedObservationLocalWord
    congr 2
    funext j
    congr 1
    funext a
    apply disorderedObservationEnergy_agrees_collar b U P D hSep hD K _ _ a
    intro x hx
    exact congrFun (h _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)) j
  rw [hEq]

private theorem disorderedObservation_transpose_restrict (U : Finset (Site L)) (P : Finset U)
    (w : Fin (M+1)→SpinConfig P) (a : Fin (M+1)→SpinConfig (SpinOutside P)) :
    (fun j (x : P)=>disorderedTransposePath (disorderedPathJoin P w a) x.1 j)=w := by
  funext j x
  exact congrArg (fun p : SpinConfig P×SpinConfig (SpinOutside P)=>p.1 x)
    ((spinRegisterSplit P).apply_symm_apply (w j,a j))

set_option maxHeartbeats 800000 in
theorem disorderedObservation_marked_path_eq (b : Boundary) (U : Finset (Site L)) (P : Finset U)
    (hSep : ∀ e∈disorderedTouchedBonds b (disorderedObservationSites U P),e⊆U)
    (K g : ℝ) (hK : 0≤K) (hg : 0≤g) (V : SpinCutMatrix (SpinOutside U))
    (O : SpinCutMatrix (SpinOutside P)) (hO : ‖O‖≤1) (M : ℕ) :
    disorderedPhysicalNestedMarkTraceMesh b U P K g V O M =
      ∑ w : Fin (M+1)→SpinConfig U,disorderedPhysicalPathMass b U K g V M w*
        disorderedObservationTest b U P K g O (disorderedTransposePath w) := by
  let t := ((M:ℝ)+1)⁻¹
  let T := exp (t • disorderedMeshFlip U g)
  let TW := exp (t • disorderedMeshFlip P g)
  let TA := exp (t • disorderedMeshFlip (SpinOutside P) g)
  let D := fun a=>exp (t • disorderedMeshDiagonal b U K g V a)
  let DX := fun w=>disorderedPhysicalObservationTransfer g t (disorderedObservationEnergy b U P K w)
  let DY := disorderedObservationOuterTransfer b U P K g t V
  let A := disorderedObservationExteriorTransfer P D TA
  let obs (w : Fin (M+1)→SpinConfig P) :=
    ((O*(disorderedObservationLocalWord b U P K g w)).trace/
      (disorderedObservationLocalWord b U P K g w).trace)
  have hFact (w : SpinConfig P) : A w=DX w⊗ₖDY w :=
    disorderedObservationPhysical_split b U P hSep K g t V w
  have hObs (w : Fin (M+1)→SpinConfig P) :
      disorderedMeshExteriorMarked A (O⊗ₖ(1:SpinCutMatrix (SpinOutside U))) w =
        disorderedMeshExteriorWeight A w*obs w := by
    have hZ : (disorderedObservationLocalWord b U P K g w).trace≠0 :=
      (disorderedPhysicalObservation_ratio M g _ hg
        (fun j=>disorderedObservationEnergy b U P K (w j))
        (fun j a=>disorderedObservationEnergy_abs b U P K hK (w j) a)
        O (fun i j=>(exterior_spectral_entry_le O i j).trans hO)).1
    rw [show A=(fun a=>DX a⊗ₖDY a) from funext hFact]
    exact disorderedSeamTransfer_marked_ratio DX DY O M w hZ
  have hTransfer :
      disorderedPhysicalNestedMarkTraceMesh b U P K g V O M=
        ∑ w : Fin (M+1)→SpinConfig P,disorderedMeshTransverseWeight TW w*
          disorderedMeshExteriorMarked A (O⊗ₖ(1:SpinCutMatrix (SpinOutside U))) w := by
    unfold disorderedPhysicalNestedMarkTraceMesh
    dsimp only
    rw [disorderedMeshPhysical_transfer]
    exact disorderedObservation_seam_trace P D g t O M
  have hReindex (w : Fin (M+1)→SpinConfig P) :
      disorderedMeshExteriorWeight A w=disorderedMeshExteriorWeight (disorderedProjectedExteriorTransfer P D TA) w := by
    unfold disorderedMeshExteriorWeight
    rw [←disorderedOrderedProduct_trace,←disorderedOrderedProduct_trace]
    let R := exteriorRegisterReindex (Equiv.prodComm (SpinConfig (SpinOutside U))
      (SpinConfig (SpinOutside P)))
    let l := ((List.finRange (M+1)).map (fun j=>disorderedProjectedExteriorTransfer P D TA (w j)))
    change ((List.map (fun j=>R (disorderedProjectedExteriorTransfer P D TA (w j)))
      (List.finRange (M+1))).prod).trace=l.prod.trace
    have hProd (ss : List (Matrix (SpinConfig (SpinOutside U)×SpinConfig (SpinOutside P))
        (SpinConfig (SpinOutside U)×SpinConfig (SpinOutside P)) ℂ)) :
        (ss.map R).prod=R ss.prod := by
      induction ss with
      | nil =>
        simp only [List.map_nil,List.prod_nil]
        ext i j
        change (1 : Matrix _ _ ℂ) i j = (1 : Matrix _ _ ℂ)
          ((Equiv.prodComm _ _).symm i) ((Equiv.prodComm _ _).symm j)
        simp [Matrix.one_apply]
      | cons x xs ih =>
        simp only [List.map_cons,List.prod_cons,ih,map_mul]
    rw [show List.map (fun j=>R (disorderedProjectedExteriorTransfer P D TA (w j)))
        (List.finRange (M+1))=l.map R by simp [l,List.map_map,Function.comp_def],
      hProd l]
    exact exteriorRegisterReindex_trace _ _
  rw [hTransfer]
  simp_rw [hObs,hReindex]
  let F (p : (Fin (M+1)→SpinConfig P)×(Fin (M+1)→SpinConfig (SpinOutside P))) :=
    (disorderedMeshTransverseWeight T (disorderedPathJoin P p.1 p.2)*
      disorderedMeshExteriorWeight D (disorderedPathJoin P p.1 p.2))*obs p.1
  have hProjection :
      (∑ w : Fin (M+1)→SpinConfig P,disorderedMeshTransverseWeight TW w*
        (disorderedMeshExteriorWeight (disorderedProjectedExteriorTransfer P D TA) w*obs w)) =
        ∑ w : Fin (M+1)→SpinConfig P,∑ a : Fin (M+1)→SpinConfig (SpinOutside P),F (w,a) := by
    apply Finset.sum_congr rfl
    intro w _
    rw [←mul_assoc,←disordered_sameMesh_marginal_path P D g t w,Finset.sum_mul]
  rw [hProjection,←Fintype.sum_prod_type F]
  symm
  apply Fintype.sum_equiv (disorderedPathJoinEquiv P M)
  intro w
  let e := disorderedPathJoinEquiv P M
  have hJoin : disorderedPathJoin P (e w).1 (e w).2=w := e.symm_apply_apply w
  change disorderedPhysicalPathMass b U K g V M w*
    disorderedObservationTest b U P K g O (disorderedTransposePath w)=F (e w)
  unfold F
  change _=(disorderedMeshTransverseWeight T (disorderedPathJoin P (e w).1 (e w).2)*
    disorderedMeshExteriorWeight D (disorderedPathJoin P (e w).1 (e w).2))*obs (e w).1
  conv_lhs => rw [←hJoin]
  unfold disorderedObservationTest
  rw [disorderedObservation_transpose_restrict]
  rfl

end TFIMCKG
