module
public import TFIMCKG.ProductTensorNumber
public import TFIMCKG.SpinInteriorTensor
public import TFIMCKG.TransportColumnLocality

/-! The on-site four-level excitation register is two qubits per site.
Changing between these literal tensor coordinates preserves the joint
Kraus operator norm and sends paired-site cuts to exact four-state cuts. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker

def excitationOneSiteEquiv : Fin 4≃(Bool→Bool) := Fintype.equivOfCardEq (by decide)

def excitationQubitRegister (s : Type*) : ExcConfig s≃SpinConfig (s×Bool) where
  toFun := fun (z : ExcConfig s) (p : s×Bool)=>excitationOneSiteEquiv (z p.1) p.2
  invFun := fun (y : SpinConfig (s×Bool)) (q : s)=>excitationOneSiteEquiv.symm (fun k=>y (q,k))
  left_inv z := by funext q;change excitationOneSiteEquiv.symm (excitationOneSiteEquiv (z q))=z q;exact excitationOneSiteEquiv.symm_apply_apply _
  right_inv y := by funext ⟨q,k⟩;exact congrFun (excitationOneSiteEquiv.apply_symm_apply (fun v=>y (q,v))) k

def excitationPairedSet {s : Type*} (S : Finset s) : Finset (s×Bool) := S×ˢFinset.univ

private def pairInsideEq {s : Type*} (S : Finset s) : excitationPairedSet S≃S×Bool where
  toFun z := (⟨z.1.1,(Finset.mem_product.mp z.2).1⟩,z.1.2)
  invFun v := ⟨(v.1.1,v.2),Finset.mem_product.mpr ⟨v.1.2,Finset.mem_univ v.2⟩⟩
  left_inv z := by cases z with | mk z h=>cases z;rfl
  right_inv v := by cases v;rfl

def excitationPairedExterior {s : Type*} [DecidableEq s] [Fintype s] (S : Finset s) :
    SpinOutside (excitationPairedSet S)≃SpinOutside S×Bool where
  toFun z := (⟨z.1.1,fun hz=>z.2 (Finset.mem_product.mpr ⟨hz,Finset.mem_univ _⟩)⟩,z.1.2)
  invFun v := ⟨(v.1.1,v.2),fun h=>v.1.2 (Finset.mem_product.mp h).1⟩
  left_inv z := by cases z with | mk z h=>cases z;rfl
  right_inv v := by cases v;rfl

private def via {u v : Type*} (e : v≃u) : (u→Bool)≃(v→Bool) where
  toFun z:=z∘e
  invFun z:=z∘e.symm
  left_inv z:=by funext i;simp
  right_inv z:=by funext i;simp

private def eIn {s : Type*} (S : Finset s) : ExcConfig S≃SpinConfig (excitationPairedSet S) :=
  (excitationQubitRegister S).trans (via (pairInsideEq S))

private def eOut {s : Type*} [DecidableEq s] [Fintype s] (S : Finset s) :
    ExcConfig (SpinOutside S)≃SpinConfig (SpinOutside (excitationPairedSet S)) :=
  (excitationQubitRegister (SpinOutside S)).trans (via (excitationPairedExterior S))

/-- Exact identification of the paired-qubit interior algebra with
the local algebra in four-level excitation coordinates. -/
theorem excitationPairedCut {L : ℕ} (S : Finset (Site L)) (B : SpinCutMatrix (excitationPairedSet S)) :
    ∃ A : Matrix (ExcConfig S) (ExcConfig S) ℂ,
      let K := (regionalMatrixReindex (excitationQubitRegister (Site L))).symm
        (spinEmbedInterior (excitationPairedSet S) B)
      K.submatrix (excitationSplit S).symm (excitationSplit S).symm=
        A ⊗ₖ (1 : Matrix (ExcConfig (SpinOutside S)) _ ℂ) := by
  classical
  refine ⟨B.submatrix (eIn S) (eIn S),?_⟩
  intro K
  ext u v
  let Z := excitationQubitRegister (Site L)
  let E := excitationSplit S
  let F := spinRegisterSplit (excitationPairedSet S)
  have hu (q : ExcConfig S×ExcConfig (SpinOutside S)) :
      F (Z (E.symm q)) = (eIn S q.1,eOut S q.2) := by
    have he (y : ExcConfig (Site L)) : F (Z y)=(eIn S (E y).1,eOut S (E y).2) := rfl
    rw [he,E.apply_symm_apply]
  change spinEmbedInterior (excitationPairedSet S) B (Z (E.symm u)) (Z (E.symm v))=_
  rw [spinEmbedInterior_entries]
  change (B ⊗ₖ (1 : SpinCutMatrix (SpinOutside (excitationPairedSet S)))) (F (Z (E.symm u))) (F (Z (E.symm v)))=_
  rw [hu,hu]
  rcases u with ⟨u₁,u₂⟩;rcases v with ⟨v₁,v₂⟩
  simp only [Matrix.kronecker_apply,Matrix.one_apply,Matrix.submatrix_apply,EmbeddingLike.apply_eq_iff_eq]

/-- Exterior reverse-Pauli summation produces exactly four copies of
the one-site spatial tail: two qubits per site and X/Z on each qubit. -/
theorem excitationPaired_tail_eq_four {L : ℕ} (S : Finset (Site L)) (f : Site L→ℝ) :
    ∑y : SpinOutside (excitationPairedSet S),∑_k : Bool,f y.1.1=
      4*∑z : SpinOutside S,f z.1 := by
  let e := excitationPairedExterior S
  have hh := e.sum_comp (fun v : SpinOutside S×Bool=>∑_k : Bool,f v.1.1)
  change (∑y,∑_k : Bool,f (e y).1.1)=_
  rw [hh,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Finset.sum_add_distrib]
  ring

end TFIMCKG
