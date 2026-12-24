module
public import TFIMCKG.ExteriorLRPauliWords
public import TFIMCKG.ExteriorLRPairedSupport
import all TFIMCKG.RegionalPauliTwirl

/-! Drop in the LR commutator bound for exterior contractions. The output is
the exact finite Pauli-word twirl, in actual paired spatial support, and
pays only the uniform original commutator bound. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator Kronecker
variable {s : Type*} [Fintype s] [DecidableEq s]

private theorem exterior_lr_words_mem_subalgebra {n g : Type*}
    [Fintype n] [DecidableEq n] (D : Subalgebra ℂ (Matrix n n ℂ))
    (u : g→Matrix n n ℂ) (l : List g) (hU : ∀a∈l,u a∈D) :
    ∀V∈exteriorLRPauliWords u l,V∈D := by
  induction l with
  | nil =>
    intro V hV
    have eh : V=1 := by simpa [exteriorLRPauliWords] using hV
    exact eh.symm ▸ D.one_mem
  | cons a l ih =>
    intro V hV
    have hh (b : g) (hb : b∈l) := hU b (List.mem_cons_of_mem _ hb)
    change V∈exteriorLRPauliWords u l ++ (exteriorLRPauliWords u l).map (fun Q=>Q*u a) at hV
    rcases List.mem_append.mp hV with h|h
    · exact ih hh V h
    · obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp h
      exact D.mul_mem (ih hh Q hQ) (hU a (List.mem_cons_self ..))

/-- Fixed exterior words on both qubits of each paired exterior site. -/
def exteriorLRPairedOutsideWordList (S : Finset s) :
    List (SpinOutside (excitationPairedSet S)×Bool) :=
  Finset.univ.toList

def exteriorLRPairedOutsideGenerators (S : Finset s) :
    (SpinOutside (excitationPairedSet S)×Bool)→SpinCutMatrix (s×Bool) :=
  fun a=>regionalXZ a.1.1 a.2

def exteriorLRPairedTwirl (S : Finset s)
    (A : ExteriorSpinHilbert s→L[ℂ]ExteriorSpinHilbert s) :
    ExteriorSpinHilbert s→L[ℂ]ExteriorSpinHilbert s :=
  let e := exteriorLRPairedMap s
  e (exteriorLRPauliTwirl (exteriorLRPairedOutsideGenerators S) (e.symm A)
    (exteriorLRPairedOutsideWordList S))

theorem exterior_lr_paired_twirl_supported (S : Finset s)
    (A : ExteriorSpinHilbert s→L[ℂ]ExteriorSpinHilbert s) :
    exteriorDoubledLocalCLM (S:Set s) (exteriorLRPairedTwirl S A) := by
  let P := excitationPairedSet S
  let e := exteriorLRPairedMap s
  let u := exteriorLRPairedOutsideGenerators S
  let l := exteriorLRPairedOutsideWordList S
  let B := exteriorLRPauliTwirl u (e.symm A) l
  have hu2 (a : SpinOutside P×Bool) : u a*u a=1 := by
    rcases a with ⟨x,k⟩
    cases k
    · exact (pow_two (pauliX x.1)).symm.trans (pauliX_sq x.1)
    · exact pauliZ_mul_self _
  have hpair (a b : SpinOutside P×Bool) :
      Commute (u a) (u b) ∨ u a*u b=-(u b*u a) :=
    qt_xz_pair a.1.1 b.1.1 a.2 b.2
  have hComm (a : SpinOutside P×Bool) : Commute B (u a) :=
    exterior_lr_pauli_twirl_commutes u (e.symm A) l hu2 hpair a (by simp [l,exteriorLRPairedOutsideWordList])
  let E := regionalMatrixReindex (spinRegisterSplit P)
  have hExt (v : ↥(unitary (SpinCutMatrix (SpinOutside P)))) :
      Commute (E B) ((1:SpinCutMatrix P)⊗ₖ(v:SpinCutMatrix (SpinOutside P))) := by
    let D := (1:SpinCutMatrix P)⊗ₖ(v:SpinCutMatrix (SpinOutside P))
    have hD : E.symm D∈spinCutAlgebra ((↑P:Set (s×Bool))ᶜ) := spinEmbedExterior_mem P _
    have h : Commute B (E.symm D) := by
      apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hD
      rintro _ ⟨x,hx,rfl|rfl⟩
      · exact hComm (⟨x,hx⟩,false)
      · exact hComm (⟨x,hx⟩,true)
    simpa only [E.apply_symm_apply] using h.map E
  obtain ⟨D,hD⟩ := regional_eq_tensor_one_of_commute_exterior (E B) hExt
  have he : B=spinEmbedInterior P D := by
    change B=E.symm (D⊗ₖ(1:SpinCutMatrix (SpinOutside P)))
    rw [←hD,E.symm_apply_apply]
  change exteriorDoubledLocalCLM (S:Set s) (e B)
  apply exterior_lr_paired_supported_to_clm S
  rw [he]
  exact spinEmbedInterior_mem P D

theorem exterior_lr_paired_twirl_error (S : Finset s)
    (A : ExteriorSpinHilbert s→L[ℂ]ExteriorSpinHilbert s) (ε : ℝ)
    (hComm : ∀B : ExteriorSpinHilbert s→L[ℂ]ExteriorSpinHilbert s,
      exteriorDoubledLocalCLM ((S:Set s)ᶜ) B→‖B‖≤1→‖A*B-B*A‖≤ε) :
    ‖A-exteriorLRPairedTwirl S A‖≤ε := by
  let P := excitationPairedSet S
  let e := exteriorLRPairedMap s
  let M := e.symm A
  let u := exteriorLRPairedOutsideGenerators S
  let l := exteriorLRPairedOutsideWordList S
  have hU (a : SpinOutside P×Bool) : (u a).IsHermitian := by
    rcases a with ⟨x,k⟩
    cases k
    · exact pauliX_conjTranspose _
    · exact pauliZ_conjTranspose _
  have hUu (a : SpinOutside P×Bool) : u a∈unitary (SpinCutMatrix (s×Bool)) := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (u a)ᴴ*u a=1
    rw [(hU a).eq]
    rcases a with ⟨x,k⟩
    cases k
    · exact (pow_two (pauliX x.1)).symm.trans (pauliX_sq x.1)
    · exact pauliZ_mul_self _
  have hUL (a : SpinOutside P×Bool) : u a∈spinCutAlgebra (excitationPairedSet Sᶜ:Set (s×Bool)) := by
    rcases a with ⟨⟨⟨x,side⟩,hx⟩,k⟩
    have hxo : x∉S := fun h=>hx (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩)
    have hh : (x,side)∈(excitationPairedSet Sᶜ:Set (s×Bool)) :=
      Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hxo,Finset.mem_univ _⟩
    cases k
    · exact pauliX_mem_spinCutAlgebra hh
    · exact pauliZ_mem_spinCutAlgebra hh
  have hErr (V : SpinCutMatrix (s×Bool)) (hV : V∈exteriorLRPauliWords u l) : ‖M-Vᴴ*M*V‖≤ε := by
    have hu := exterior_lr_pauliWords_unitary u l (fun a _=>hUu a) V hV
    have hs := exterior_lr_words_mem_subalgebra
      (spinCutAlgebra (excitationPairedSet Sᶜ:Set (s×Bool))) u l (fun a _=>hUL a) V hV
    have hB := exterior_lr_paired_supported_to_clm Sᶜ hs
    rw [Finset.coe_compl] at hB
    have hVn : ‖e V‖≤1 := by
      rw [show ‖e V‖=‖V‖ from exterior_lr_pairedMap_norm V,
        CStarRing.norm_of_mem_unitary hu]
    have hM : e M=A := e.apply_symm_apply A
    have hObs := hComm (e V) hB hVn
    have hVstar : Vᴴ*V=1 := Matrix.mem_unitaryGroup_iff'.mp hu
    have hE : M-Vᴴ*M*V=-(Vᴴ*(M*V-V*M)) := by
      rw [Matrix.mul_sub,←mul_assoc Vᴴ V M,hVstar,one_mul]
      noncomm_ring
    have hIso : ‖e (M*V-V*M)‖=‖M*V-V*M‖ := exterior_lr_pairedMap_norm _
    rw [map_sub,map_mul,map_mul,hM] at hIso
    rw [hE,norm_neg,CStarRing.norm_mem_unitary_mul]
    · exact hIso ▸ hObs
    · apply Matrix.mem_unitaryGroup_iff'.mpr
      change (Vᴴ)ᴴ*Vᴴ=1
      rw [Matrix.conjTranspose_conjTranspose]
      exact mul_eq_one_comm.mp hVstar
  have h := exterior_lr_pauli_twirl_norm_error u M l hU ε hErr
  have he : ‖e (M-exteriorLRPauliTwirl u M l)‖=‖M-exteriorLRPauliTwirl u M l‖ :=
    exterior_lr_pairedMap_norm _
  rw [map_sub,show e M=A from e.apply_symm_apply A] at he
  exact he.trans_le h

/-- The exterior commutator estimate from the finite LR recursion is the
only dynamical input needed for the final spatial approximant. -/
theorem exterior_lr_paired_conjugation_approx (S : Finset s)
    (A : ExteriorSpinHilbert s→L[ℂ]ExteriorSpinHilbert s) (ε : ℝ)
    (hComm : ∀B : ExteriorSpinHilbert s→L[ℂ]ExteriorSpinHilbert s,
      exteriorDoubledLocalCLM ((S:Set s)ᶜ) B→‖B‖≤1→‖A*B-B*A‖≤ε) :
    ∃ V : ExteriorSpinHilbert s→L[ℂ]ExteriorSpinHilbert s,
      exteriorDoubledLocalCLM (S:Set s) V ∧ ‖A-V‖≤ε :=
  ⟨exteriorLRPairedTwirl S A, exterior_lr_paired_twirl_supported S A,
    exterior_lr_paired_twirl_error S A ε hComm⟩

end TFIMCKG
