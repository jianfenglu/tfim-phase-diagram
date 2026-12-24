module
public import TFIMCKG.CriticalDissipativeVolterra
public import TFIMCKG.CriticalDarkParentLift
public import TFIMCKG.ExteriorLRPairedTwirl
public import TFIMCKG.ExteriorLROverlap

/-! Build the actual normalized paired Pauli conditional expectation
and its complementary influence I−E. Bimodule linearity for disjoint
operators proves the honest complement commutation, and the range
support gives the annihilation factor for centered shell differences. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical CStarAlgebra BigOperators Matrix Matrix.Norms.L2Operator

section Abstract
variable {A G : Type*} [NormedRing A] [NormedAlgebra ℂ A]

def criticalPauliExpectationCLM (u : G→A) : List G→(A→L[ℂ]A)
  | [] => 1
  | a::l =>
    ((1/2:ℂ) • (1+ContinuousLinearMap.mulLeftRight ℂ A (u a) (u a)))*
      criticalPauliExpectationCLM u l

theorem criticalPauliExpectationCLM_cons (u : G→A) (a : G) (l : List G) (B : A) :
    criticalPauliExpectationCLM u (a::l) B=(1/2:ℂ) •
      (criticalPauliExpectationCLM u l B+u a*criticalPauliExpectationCLM u l B*u a) := rfl

theorem criticalPauliExpectationCLM_apply_norm_le (u : G→A) (l : List G) (B : A)
    (hu : ∀ a∈l,‖u a‖≤1) : ‖criticalPauliExpectationCLM u l B‖≤‖B‖ := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    let C := criticalPauliExpectationCLM u l B
    have hC : ‖C‖≤‖B‖ := ih fun j hj=>hu j (List.mem_cons_of_mem _ hj)
    have ha := hu a (List.mem_cons_self ..)
    have hU : ‖u a*C*u a‖≤‖C‖ := by
      calc
        _ ≤ (‖u a‖*‖C‖)*‖u a‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (1*‖C‖)*1 := by gcongr
        _ = _ := by simp
    rw [criticalPauliExpectationCLM_cons,norm_smul,show ‖(1/2:ℂ)‖=(1/2:ℝ) by
      rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.norm_real,Real.norm_eq_abs]
      norm_num]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans (by linarith only [hC,hU])

theorem criticalPauliExpectationCLM_bimodule (u : G→A) (l : List G) (L B R : A)
    (hL : ∀ a∈l,Commute (u a) L) (hR : ∀ a∈l,Commute R (u a)) :
    criticalPauliExpectationCLM u l (L*B*R)=L*criticalPauliExpectationCLM u l B*R := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hleft := hL a (List.mem_cons_self ..)
    have hright := hR a (List.mem_cons_self ..)
    rw [criticalPauliExpectationCLM_cons,criticalPauliExpectationCLM_cons,
      ih (fun j hj=>hL j (List.mem_cons_of_mem _ hj)) (fun j hj=>hR j (List.mem_cons_of_mem _ hj)),
      Algebra.mul_smul_comm,Algebra.smul_mul_assoc]
    congr 1
    simp only [mul_add,add_mul]
    have he : ∀ C : A,u a*(L*C*R)*u a=L*(u a*C*u a)*R := by
      intro C
      calc
        _ = (u a*L)*C*(R*u a) := by simp only [mul_assoc]
        _ = (L*u a)*C*(u a*R) := by rw [hleft.eq,hright.eq]
        _ = _ := by simp only [mul_assoc]
    rw [he]

private theorem critical_complex_half_double (B : A) : (1/2:ℂ) • (B+B)=B := by
  rw [←two_smul ℂ B,smul_smul]
  norm_num

theorem criticalPauliExpectationCLM_fix (u : G→A) (l : List G) (B : A)
    (hu : ∀ a∈l,u a*u a=1) (hB : ∀ a∈l,Commute (u a) B) :
    criticalPauliExpectationCLM u l B=B := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := hu a (List.mem_cons_self ..)
    have hca := hB a (List.mem_cons_self ..)
    rw [criticalPauliExpectationCLM_cons,
      ih (fun j hj=>hu j (List.mem_cons_of_mem _ hj)) (fun j hj=>hB j (List.mem_cons_of_mem _ hj)),
      hca.eq,mul_assoc,ha,mul_one,critical_complex_half_double]

end Abstract

section Paired
variable {s : Type*} [Fintype s] [DecidableEq s]

abbrev CriticalPairedOp (s : Type*) [Fintype s] := ExteriorSpinHilbert s→L[ℂ]ExteriorSpinHilbert s

def criticalPauliPairedExpectation (X : Finset s) : CriticalPairedOp s→L[ℂ]CriticalPairedOp s :=
  criticalPauliExpectationCLM
    (fun a=>exteriorLRPairedMap s (exteriorLRPairedOutsideGenerators Xᶜ a))
    (exteriorLRPairedOutsideWordList Xᶜ)

def criticalPauliPairedInfluence (X : Finset s) : CriticalPairedOp s→L[ℂ]CriticalPairedOp s :=
  1-criticalPauliPairedExpectation X

theorem criticalPauliPairedExpectation_read (X : Finset s) (A : CriticalPairedOp s) :
    criticalPauliPairedExpectation X A=exteriorLRPairedTwirl Xᶜ A := by
  let e := exteriorLRPairedMap s
  let u := exteriorLRPairedOutsideGenerators Xᶜ
  let B := e.symm A
  let l := exteriorLRPairedOutsideWordList Xᶜ
  have he : A=e B := (e.apply_symm_apply A).symm
  have h (w : List _) :
      criticalPauliExpectationCLM (fun a=>e (u a)) w (e B)=
        e (exteriorLRPauliTwirl u B w) := by
    induction w with
    | nil => rfl
    | cons a l ih =>
      rw [criticalPauliExpectationCLM_cons,ih,exteriorLRPauliTwirl,map_smul,map_add,map_mul,map_mul]
  change criticalPauliExpectationCLM (fun a=>e (u a)) l A=e (exteriorLRPauliTwirl u B l)
  conv_lhs => rw [he]
  exact h l

theorem criticalPauliPairedExpectation_support (X : Finset s) (A : CriticalPairedOp s) :
    exteriorDoubledLocalCLM ((X:Set s)ᶜ) (criticalPauliPairedExpectation X A) := by
  rw [criticalPauliPairedExpectation_read,←Finset.coe_compl]
  exact exterior_lr_paired_twirl_supported Xᶜ A

private theorem criticalPauliPairedGenerator_hermitian (X : Finset s)
    (a : SpinOutside (excitationPairedSet Xᶜ)×Bool) :
    (exteriorLRPairedOutsideGenerators Xᶜ a).IsHermitian := by
  rcases a with ⟨x,k⟩
  cases k
  · exact pauliX_conjTranspose _
  · exact pauliZ_conjTranspose _

private theorem criticalPauliPairedGenerator_square (X : Finset s)
    (a : SpinOutside (excitationPairedSet Xᶜ)×Bool) :
    exteriorLRPairedOutsideGenerators Xᶜ a*exteriorLRPairedOutsideGenerators Xᶜ a=1 := by
  rcases a with ⟨x,k⟩
  cases k
  · exact (pow_two (pauliX x.1)).symm.trans (pauliX_sq x.1)
  · exact pauliZ_mul_self _

private theorem criticalPauliPairedGenerator_support (X : Finset s)
    (a : SpinOutside (excitationPairedSet Xᶜ)×Bool) :
    exteriorDoubledLocalCLM (X:Set s)
      (exteriorLRPairedMap s (exteriorLRPairedOutsideGenerators Xᶜ a)) := by
  apply exterior_lr_paired_supported_to_clm X
  rcases a with ⟨⟨⟨x,side⟩,hx⟩,k⟩
  have hxo : x∉Xᶜ := fun h=>hx (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩)
  have hh : (x,side)∈(excitationPairedSet X:Set (s×Bool)) :=
    Finset.mem_product.mpr ⟨by simpa only [Finset.mem_compl,not_not] using hxo,Finset.mem_univ _⟩
  cases k
  · exact pauliX_mem_spinCutAlgebra hh
  · exact pauliZ_mem_spinCutAlgebra hh

theorem criticalPauliPairedExpectation_apply_norm_le (X : Finset s) (B : CriticalPairedOp s) :
    ‖criticalPauliPairedExpectation X B‖≤‖B‖ := by
  unfold criticalPauliPairedExpectation
  apply criticalPauliExpectationCLM_apply_norm_le
  intro a _
  rw [exterior_lr_pairedMap_norm]
  have hu : exteriorLRPairedOutsideGenerators Xᶜ a∈unitary (SpinCutMatrix (s×Bool)) := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (exteriorLRPairedOutsideGenerators Xᶜ a)ᴴ*exteriorLRPairedOutsideGenerators Xᶜ a=1
    rw [(criticalPauliPairedGenerator_hermitian X a).eq]
    exact criticalPauliPairedGenerator_square X a
  rw [CStarRing.norm_of_mem_unitary hu]

theorem criticalPauliPairedInfluence_norm_le_two (X : Finset s) :
    ‖criticalPauliPairedInfluence X‖≤2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro B
  change ‖B-criticalPauliPairedExpectation X B‖≤2*‖B‖
  exact (norm_sub_le _ _).trans (by linarith [criticalPauliPairedExpectation_apply_norm_le X B])

theorem criticalPauliPairedExpectation_fixes_disjoint (X : Finset s)
    {Y : Set s} (hd : Disjoint (X:Set s) Y) (B : CriticalPairedOp s)
    (hB : exteriorDoubledLocalCLM Y B) :
    criticalPauliPairedExpectation X B=B := by
  unfold criticalPauliPairedExpectation
  apply criticalPauliExpectationCLM_fix
  · intro a _
    rw [←map_mul,criticalPauliPairedGenerator_square X a,map_one]
  · intro a _
    exact exterior_lr_doubled_local_disjoint_commute hd (criticalPauliPairedGenerator_support X a) hB

theorem criticalPauliPairedInfluence_zero_disjoint (X : Finset s)
    {Y : Set s} (hd : Disjoint (X:Set s) Y) (B : CriticalPairedOp s)
    (hB : exteriorDoubledLocalCLM Y B) : criticalPauliPairedInfluence X B=0 := by
  change B-criticalPauliPairedExpectation X B=0
  rw [criticalPauliPairedExpectation_fixes_disjoint X hd B hB,sub_self]

theorem criticalPauliPairedExpectation_bimodule_disjoint (X : Finset s)
    {Y : Set s} (hd : Disjoint (X:Set s) Y) (L B R : CriticalPairedOp s)
    (hL : exteriorDoubledLocalCLM Y L) (hR : exteriorDoubledLocalCLM Y R) :
    criticalPauliPairedExpectation X (L*B*R)=L*criticalPauliPairedExpectation X B*R := by
  unfold criticalPauliPairedExpectation
  apply criticalPauliExpectationCLM_bimodule
  · intro a _
    exact exterior_lr_doubled_local_disjoint_commute hd (criticalPauliPairedGenerator_support X a) hL
  · intro a _
    exact (exterior_lr_doubled_local_disjoint_commute hd (criticalPauliPairedGenerator_support X a) hR).symm

private theorem criticalAuxDarkJump_zero_of_commutes (J A : CriticalPairedOp s)
    (hJ : Commute J A) (hJ' : Commute (star J) A) : criticalAuxDarkJump J A=0 := by
  rw [criticalAuxDarkJump_apply]
  have hFirst : star J*A*J=star J*J*A := by simp only [mul_assoc,hJ.symm.eq]
  have hSecond : A*(star J*J)=star J*J*A := (hJ'.symm.mul_right hJ.symm).eq
  rw [hFirst,hSecond,two_smul ℂ (star J*J*A)]
  abel

theorem criticalPauliPairedDarkJump_influence_factor
    (X : Finset s) (J : CriticalPairedOp s)
    (hJ : exteriorDoubledLocalCLM (X:Set s) J)
    (hJ' : exteriorDoubledLocalCLM (X:Set s) (star J)) :
    criticalAuxDarkJump J*criticalPauliPairedInfluence X=criticalAuxDarkJump J := by
  have hZero : criticalAuxDarkJump J*criticalPauliPairedExpectation X=0 := by
    apply ContinuousLinearMap.ext
    intro A
    change criticalAuxDarkJump J (criticalPauliPairedExpectation X A)=0
    apply criticalAuxDarkJump_zero_of_commutes
    · exact exterior_lr_doubled_local_disjoint_commute disjoint_compl_right hJ
        (criticalPauliPairedExpectation_support X A)
    · exact exterior_lr_doubled_local_disjoint_commute disjoint_compl_right hJ'
        (criticalPauliPairedExpectation_support X A)
  unfold criticalPauliPairedInfluence
  rw [mul_sub,mul_one,hZero,sub_zero]

theorem criticalPauliPairedDarkJump_disjoint_influence_commute
    (X : Finset s) {Y : Set s} (hd : Disjoint (X:Set s) Y) (J : CriticalPairedOp s)
    (hJ : exteriorDoubledLocalCLM Y J) (hJ' : exteriorDoubledLocalCLM Y (star J)) :
    Commute (criticalPauliPairedInfluence X) (criticalAuxDarkJump J) := by
  have hE : Commute (criticalPauliPairedExpectation X) (criticalAuxDarkJump J) := by
    change criticalPauliPairedExpectation X*criticalAuxDarkJump J=
      criticalAuxDarkJump J*criticalPauliPairedExpectation X
    apply ContinuousLinearMap.ext
    intro A
    let T := criticalPauliPairedExpectation X
    let K := star J*J
    have hK : exteriorDoubledLocalCLM Y K := exterior_doubled_local_clm_mul hJ' hJ
    have hOne := exterior_doubled_local_clm_one (ι:=s) Y
    have hleft : T (K*A)=K*T A := by
      simpa only [mul_one] using criticalPauliPairedExpectation_bimodule_disjoint X hd K A 1 hK hOne
    have hright : T (A*K)=T A*K := by
      simpa only [one_mul] using criticalPauliPairedExpectation_bimodule_disjoint X hd 1 A K hOne hK
    change T (criticalAuxDarkJump J A)=criticalAuxDarkJump J (T A)
    simp only [criticalAuxDarkJump_apply,map_sub,map_smul]
    rw [hleft,hright,criticalPauliPairedExpectation_bimodule_disjoint X hd _ _ _ hJ' hJ]
  unfold criticalPauliPairedInfluence
  change (1-criticalPauliPairedExpectation X)*criticalAuxDarkJump J=
    criticalAuxDarkJump J*(1-criticalPauliPairedExpectation X)
  apply ContinuousLinearMap.ext
  intro A
  have he := DFunLike.congr_fun hE.eq A
  change criticalPauliPairedExpectation X (criticalAuxDarkJump J A)=
    criticalAuxDarkJump J (criticalPauliPairedExpectation X A) at he
  change criticalAuxDarkJump J A-criticalPauliPairedExpectation X (criticalAuxDarkJump J A)=
    criticalAuxDarkJump J (A-criticalPauliPairedExpectation X A)
  rw [map_sub,he]

end Paired
end TFIMCKG
