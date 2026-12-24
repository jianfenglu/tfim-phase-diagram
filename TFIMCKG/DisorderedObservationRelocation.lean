module
public import TFIMCKG.DisorderedMarkedMeshProjection
public import TFIMCKG.DisorderedPhysicalSeamRatio
/-! Move an observable supported on a selected subset of the expanded
spin register into the exterior seam while retaining the exact same
original Trotter step and mesh. The selected coordinates are not
projectively measured by this operation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace Filter
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator Kronecker Topology

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

def disorderedObservationRegister (P : Finset S) :
    (E×SpinConfig S) ≃ ((SpinConfig (SpinOutside P)×E)×SpinConfig P) where
  toFun x := (((spinRegisterSplit P x.2).2,x.1),(spinRegisterSplit P x.2).1)
  invFun x := (x.1.2,(spinRegisterSplit P).symm (x.2,x.1.1))
  left_inv x := by
    rcases x with ⟨e,u⟩
    exact congrArg (Prod.mk e) ((spinRegisterSplit P).symm_apply_apply u)
  right_inv x := by
    rcases x with ⟨⟨a,e⟩,w⟩
    exact congrArg (fun p : SpinConfig P×SpinConfig (SpinOutside P)=>((p.2,e),p.1))
      ((spinRegisterSplit P).apply_symm_apply (w,a))

def disorderedObservationExteriorTransfer (P : Finset S)
    (D : SpinConfig S→Matrix E E ℂ) (TA : SpinCutMatrix (SpinOutside P))
    (w : SpinConfig P) : Matrix (SpinConfig (SpinOutside P)×E) (SpinConfig (SpinOutside P)×E) ℂ :=
  exteriorRegisterReindex (Equiv.prodComm E (SpinConfig (SpinOutside P)))
    (disorderedProjectedExteriorTransfer P D TA w)

theorem disorderedObservationExteriorTransfer_entry (P : Finset S)
    (D : SpinConfig S→Matrix E E ℂ) (TA : SpinCutMatrix (SpinOutside P))
    (w : SpinConfig P) (a b : SpinConfig (SpinOutside P)) (x y : E) :
    disorderedObservationExteriorTransfer P D TA w (a,x) (b,y)=
    D ((spinRegisterSplit P).symm (w,a)) x y*TA a b := by
  change disorderedProjectedExteriorTransfer P D TA w (x,a) (y,b)=_
  exact disorderedMeshFactor_entry _ _ _ _ _ _

theorem disorderedObservation_reindex_transfer (P : Finset S) (D : SpinConfig S→Matrix E E ℂ)
    (T : SpinCutMatrix S) (TW : SpinCutMatrix P) (TA : SpinCutMatrix (SpinOutside P))
    (hT : ∀ w w' a a',T ((spinRegisterSplit P).symm (w,a)) ((spinRegisterSplit P).symm (w',a'))=
      TW w w'*TA a a') :
    exteriorRegisterReindex (disorderedObservationRegister P) (disorderedMeshFactor D T) =
      disorderedMeshFactor (disorderedObservationExteriorTransfer P D TA) TW := by
  ext x y
  rcases x with ⟨⟨a,u⟩,w⟩
  rcases y with ⟨⟨a',u'⟩,w'⟩
  change disorderedMeshFactor D T (u,(spinRegisterSplit P).symm (w,a))
    (u',(spinRegisterSplit P).symm (w',a'))=
    disorderedMeshFactor (disorderedObservationExteriorTransfer P D TA) TW ((a,u),w) ((a',u'),w')
  rw [disorderedMeshFactor_entry,disorderedMeshFactor_entry,
    disorderedObservationExteriorTransfer_entry,hT]
  ring

theorem disorderedObservation_reindex_mark (P : Finset S) (O : SpinCutMatrix (SpinOutside P)) :
    exteriorRegisterReindex (disorderedObservationRegister (E:=E) P)
      ((1 : Matrix E E ℂ) ⊗ₖ spinEmbedExterior P O) =
      (O⊗ₖ(1 : Matrix E E ℂ))⊗ₖ(1 : SpinCutMatrix P) := by
  ext x y
  rcases x with ⟨⟨a,u⟩,w⟩
  rcases y with ⟨⟨a',u'⟩,w'⟩
  change ((1 : Matrix E E ℂ)⊗ₖspinEmbedExterior P O) (u,(spinRegisterSplit P).symm (w,a))
    (u',(spinRegisterSplit P).symm (w',a')) = _
  rw [Matrix.kronecker_apply,spinEmbedExterior_entries,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simp only [Matrix.kronecker_apply]
  ring

theorem disorderedObservation_transverse_split (P : Finset S) (g t : ℝ)
    (w w' : SpinConfig P) (a a' : SpinConfig (SpinOutside P)) :
    exp (t • disorderedMeshFlip S g) ((spinRegisterSplit P).symm (w,a))
      ((spinRegisterSplit P).symm (w',a')) =
      exp (t • disorderedMeshFlip P g) w w' * exp (t • disorderedMeshFlip (SpinOutside P) g) a a' := by
  rw [disorderedSameMesh_transverse_entry,disorderedSameMesh_transverse_entry,
    disorderedSameMesh_transverse_entry,←Complex.ofReal_mul]
  congr 1
  let f (x : S) := transverseKernelFactor (t*g) ((spinRegisterSplit P).symm (w,a) x)
    ((spinRegisterSplit P).symm (w',a') x)
  change (∏ x,f x)=_
  rw [← Finset.prod_mul_prod_compl P f]
  have hi : (∏ x∈P,f x)=(∏ x : P,f x.1) := Finset.prod_subtype P (fun x=>Iff.rfl) f
  have ho : (∏ x∈Pᶜ,f x)=(∏ x : SpinOutside P,f x.1) :=
    Finset.prod_subtype Pᶜ (fun x=>by simp) f
  rw [hi,ho]
  have hIn (v : SpinConfig P) (u : SpinConfig (SpinOutside P)) (x : P) :
      (spinRegisterSplit P).symm (v,u) x.1=v x :=
    congrArg (fun p : SpinConfig P×SpinConfig (SpinOutside P)=>p.1 x)
      ((spinRegisterSplit P).apply_symm_apply (v,u))
  have hOut (v : SpinConfig P) (u : SpinConfig (SpinOutside P)) (x : SpinOutside P) :
      (spinRegisterSplit P).symm (v,u) x.1=u x :=
    congrArg (fun p : SpinConfig P×SpinConfig (SpinOutside P)=>p.2 x)
      ((spinRegisterSplit P).apply_symm_apply (v,u))
  simp only [f,hIn,hOut]

theorem disorderedObservation_seam_trace (P : Finset S) (D : SpinConfig S→Matrix E E ℂ)
    (g t : ℝ) (O : SpinCutMatrix (SpinOutside P)) (M : ℕ) :
    let T := exp (t • disorderedMeshFlip S g)
    let TW := exp (t • disorderedMeshFlip P g)
    let TA := exp (t • disorderedMeshFlip (SpinOutside P) g)
    ((((1 : Matrix E E ℂ) ⊗ₖ spinEmbedExterior P O)*(disorderedMeshFactor D T)^(M+1))).trace =
      ∑ w : Fin (M+1)→SpinConfig P,disorderedMeshTransverseWeight TW w *
        disorderedMeshExteriorMarked (disorderedObservationExteriorTransfer P D TA)
          (O⊗ₖ(1:Matrix E E ℂ)) w := by
  intro T TW TA
  let R := exteriorRegisterReindex (disorderedObservationRegister (E:=E) P)
  rw [←exteriorRegisterReindex_trace (disorderedObservationRegister (E:=E) P)]
  change (R (((1 : Matrix E E ℂ)⊗ₖspinEmbedExterior P O)*(disorderedMeshFactor D T)^(M+1))).trace=_
  rw [map_mul,map_pow]
  have hm : R ((1 : Matrix E E ℂ)⊗ₖspinEmbedExterior P O) =
      (O⊗ₖ(1 : Matrix E E ℂ))⊗ₖ(1 : SpinCutMatrix P) :=
    disorderedObservation_reindex_mark P O
  have hTransfer : R (disorderedMeshFactor D T)=
      disorderedMeshFactor (disorderedObservationExteriorTransfer P D TA) TW :=
    disorderedObservation_reindex_transfer P D T TW TA (disorderedObservation_transverse_split P g t)
  rw [hm,hTransfer,disorderedMesh_marked_trace_sum]

end TFIMCKG
