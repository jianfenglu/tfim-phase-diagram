module
public import TFIMCKG.RegionalColumnPropagation

/-! Quantitatively project arbitrary columns onto exterior commutants, using
only errors for the two physical Pauli generators at each excluded site. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker CStarAlgebra
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

private def qtw (U A : Matrix n n ℂ) := (1/2:ℂ) • (A+U*A*U)

private theorem qtw_comm_self (U A : Matrix n n ℂ) (hU : U*U=1) : Commute (qtw U A) U := by
  apply Commute.smul_left
  change (A+U*A*U)*U = U*(A+U*A*U)
  have h₁ : (U*A*U)*U=U*A := by rw [mul_assoc _ U U,hU,mul_one]
  have h₂ : U*(U*A*U)=A*U := by rw [← mul_assoc,← mul_assoc,hU,one_mul]
  rw [Matrix.add_mul,Matrix.mul_add,h₁,h₂,add_comm]

private theorem qtw_preserve (U V A : Matrix n n ℂ) (hA : Commute A V)
    (hUV : Commute U V ∨ U*V = -(V*U)) : Commute (qtw U A) V := by
  apply Commute.smul_left
  apply hA.add_left
  rcases hUV with h|h
  · exact (h.mul_left hA).mul_left h
  · change U*A*U*V=V*(U*A*U)
    calc
      _=U*(A*(U*V)) := by simp [mul_assoc]
      _ = U*(A*(-(V*U))) := congrArg (fun Z => U*(A*Z)) h
      _ = -((U*V)*(A*U)) := by
        simp only [Matrix.mul_neg,neg_inj]
        rw [← mul_assoc A V U,hA.eq]; simp only [mul_assoc]
      _ = V*(U*A*U) := by rw [h,Matrix.neg_mul,neg_neg]; simp only [mul_assoc]

omit [DecidableEq n] in
private theorem qtGram (A : ι→Matrix n n ℂ) :
    (regionalKrausColumn A)ᴴ*regionalKrausColumn A=∑ i,(A i)ᴴ*A i := by
  ext i j; simp [regionalKrausColumn,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply]

private theorem qtLeft (U : Matrix n n ℂ) (hU : Uᴴ*U=1) (A : ι→Matrix n n ℂ) :
    ‖regionalKrausColumn (fun j => U*A j)‖=‖regionalKrausColumn A‖ := by
  have hg : (regionalKrausColumn (fun j => U*A j))ᴴ*regionalKrausColumn (fun j => U*A j)=
      (regionalKrausColumn A)ᴴ*regionalKrausColumn A := by
    rw [qtGram,qtGram]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.conjTranspose_mul,mul_assoc,← mul_assoc Uᴴ U,hU,one_mul]
  have h := congrArg norm hg
  simp only [Matrix.l2_opNorm_conjTranspose_mul_self] at h
  nlinarith [norm_nonneg (regionalKrausColumn (fun j => U*A j)),norm_nonneg (regionalKrausColumn A)]

private theorem qtConj_le (U : Matrix n n ℂ) (hU : Uᴴ*U=1) (h : ‖U‖≤1) (A : ι→Matrix n n ℂ) :
    ‖regionalKrausColumn (fun i => U*A i*U)‖≤‖regionalKrausColumn A‖ := by
  change ‖regionalKrausColumn (fun i => U*A i)*U‖≤_
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [qtLeft U hU A]
  exact mul_le_of_le_one_right (norm_nonneg _) h

private theorem qt_contract (U : Matrix n n ℂ) (hU : Uᴴ*U=1) (h : ‖U‖≤1) (A : ι→Matrix n n ℂ) :
    ‖regionalKrausColumn (fun i => qtw U (A i))‖≤‖regionalKrausColumn A‖ := by
  change ‖(1/2:ℂ) • (regionalKrausColumn A+regionalKrausColumn (fun i => U*A i*U))‖≤_
  rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  linarith [norm_add_le (regionalKrausColumn A) (regionalKrausColumn (fun i => U*A i*U)),qtConj_le U hU h A]

private theorem qt_err (U : Matrix n n ℂ) (hU : U*U=1) (h : ‖U‖≤1) (A : ι→Matrix n n ℂ) :
    ‖regionalKrausColumn (fun j => qtw U (A j)-A j)‖ ≤
      (1/2:ℝ)*‖regionalKrausColumn (fun j => entropyColumnAd U (A j))‖ := by
  have he (B : Matrix n n ℂ) : qtw U B-B=(1/2:ℂ) • ((entropyColumnAd U B)*U) := by
    simp only [qtw,entropyColumnAd,Matrix.sub_mul,mul_assoc B U U,hU,mul_one,smul_add,smul_sub]
    module
  simp_rw [he]
  change ‖(1/2:ℂ) • (regionalKrausColumn (fun j => entropyColumnAd U (A j))*U)‖ ≤ _
  rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h)

omit [DecidableEq n] in
private theorem qt_sub_aux (U A B : Matrix n n ℂ) :
    qtw U A-qtw U B=qtw U (A-B) := by
  simp only [qtw,Matrix.mul_sub,Matrix.sub_mul,smul_add,smul_sub]; abel

/-- For any finite collection of selfadjoint involutions that commute up to
sign, twirling all of them simultaneously makes the entire operator column
commute exactly. Only the original generators' collective commutator norm
is paid, once each. -/
theorem regional_involution_twirl {G : Type*} [DecidableEq G] (F : Finset G)
    (u : G→Matrix n n ℂ) (hS : ∀ j,(u j).IsHermitian) (hU : ∀ j,u j*u j=1)
    (hn : ∀ j,‖u j‖≤1) (hp : ∀ i j,Commute (u i) (u j) ∨ u i*u j=-(u j*u i))
    (A : ι→Matrix n n ℂ) : ∃ B : ι→Matrix n n ℂ,
    (∀ i∈F,∀ j,Commute (B j) (u i)) ∧
    ‖regionalKrausColumn (fun j => B j-A j)‖ ≤
      ∑ i∈F, (1/2:ℝ)*‖regionalKrausColumn (fun j => entropyColumnAd (u i) (A j))‖ := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨A,by simp,?_⟩
    have he : regionalKrausColumn (fun j => A j-A j)=0 := by ext ⟨j,k⟩ i; simp [regionalKrausColumn]
    rw [he,norm_zero,Finset.sum_empty]
  | @insert k S hk ih =>
    obtain ⟨B,hB,he⟩ := ih
    refine ⟨fun j => qtw (u k) (B j),?_,?_⟩
    · intro i hi j
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact qtw_comm_self _ _ (hU _)
      · exact qtw_preserve _ _ _ (hB i hi j) (hp k i)
    · let U := u k
      have ht : Uᴴ*U=1 := (hS k).eq ▸ hU k
      have hall (j : ι) : qtw U (B j)-A j =
          (qtw U (A j)-A j)+qtw U (B j-A j) := by rw [← qt_sub_aux]; abel
      rw [Finset.sum_insert hk]
      change ‖regionalKrausColumn (fun j => qtw U (B j)-A j)‖ ≤ _
      simp_rw [hall]
      change ‖regionalKrausColumn (fun j => qtw U (A j)-A j)+
        regionalKrausColumn (fun j => qtw U (B j-A j))‖ ≤ _
      exact (norm_add_le _ _).trans (add_le_add (qt_err U (hU k) (hn k) A)
        ((qt_contract U ht (hn k) _).trans he))



def regionalXZ {s : Type*} [Fintype s] [DecidableEq s] (x : s) (k : Bool) : SpinCutMatrix s :=
  if k then pauliZ x else pauliX x

private theorem qt_xz_same {s : Type*} [Fintype s] [DecidableEq s] (x : s) :
    pauliX x*pauliZ x= -(pauliZ x*pauliX x) := by
  have hd : pauliZ x=Matrix.diagonal (fun z : SpinConfig s => (spin (z x):ℂ)) := by
    ext i j; by_cases h:i=j <;> simp [pauliZ,Matrix.diagonal,h]
  ext q v
  rw [hd,Matrix.mul_diagonal,Matrix.neg_apply,Matrix.diagonal_mul]
  by_cases h : q=flip x v
  · subst q; simp [pauliX,spin_not]
  · simp [pauliX,h]

private theorem qt_xz_mem {s : Type*} [Fintype s] [DecidableEq s] (x : s) (k : Bool) :
    regionalXZ x k∈spinCutAlgebra ({x} : Set s) := by
  cases k
  · exact pauliX_mem_spinCutAlgebra (Set.mem_singleton x)
  · exact pauliZ_mem_spinCutAlgebra (Set.mem_singleton x)

private theorem qt_xz_pair {s : Type*} [Fintype s] [DecidableEq s] (x y : s) (k l : Bool) :
    Commute (regionalXZ x k) (regionalXZ y l) ∨
    regionalXZ x k*regionalXZ y l=-(regionalXZ y l*regionalXZ x k) := by
  by_cases h : x=y
  · subst y; cases k <;> cases l
    · exact Or.inl (Commute.refl _)
    · exact Or.inr (qt_xz_same x)
    · apply Or.inr
      change pauliZ x*pauliX x=-(pauliX x*pauliZ x)
      rw [qt_xz_same,neg_neg]
    · exact Or.inl (Commute.refl _)
  · exact Or.inl (commute_of_spinCutAlgebra_disjoint (Set.disjoint_singleton.mpr h)
      (qt_xz_mem x k) (qt_xz_mem y l))

/-- An exterior Pauli test for an arbitrary physical column. It suffices to
bound commutators of the unmodified column with the two generators at each
exterior site. The resulting simultaneous approximants are strictly inside
S and no factor counts Kraus labels. -/
theorem spin_column_localize_of_pauli {s : Type*} [Fintype s] [DecidableEq s] (S : Finset s)
    (A : ι→SpinCutMatrix s) :
    let E := regionalMatrixReindex (spinRegisterSplit S)
    ∃ D : ι→SpinCutMatrix S,
    ‖regionalKrausColumn (fun j => E.symm (D j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))-A j)‖ ≤
      ∑ y : SpinOutside S, ∑ k : Bool, (1/2:ℝ)*
        ‖regionalKrausColumn (fun j => entropyColumnAd (regionalXZ y.1 k) (A j))‖ := by
  intro E
  let u (l : SpinOutside S × Bool) := regionalXZ l.1.1 l.2
  have hu (i) : (u i).IsHermitian := by
    rcases i with ⟨x,b⟩; cases b
    · exact pauliX_conjTranspose _
    · exact pauliZ_conjTranspose _
  have hu2 (i) : u i*u i=1 := by
    rcases i with ⟨x,b⟩; cases b
    · exact (pow_two (pauliX x.1)).symm.trans (pauliX_sq x.1)
    · exact pauliZ_mul_self _
  have hn (i) : ‖u i‖≤1 := by
    rcases i with ⟨x,b⟩; cases b
    · exact (norm_pauliX_spectral _).le
    · exact (norm_pauliZ_spectral _).le
  obtain ⟨B,hB,hB'⟩ := regional_involution_twirl Finset.univ u hu hu2 hn
    (fun i k => qt_xz_pair i.1.1 k.1.1 i.2 k.2) A
  have hcomm (j : ι) (v : ↥(unitary (SpinCutMatrix (SpinOutside S)))) :
      Commute (E (B j)) ((1 : SpinCutMatrix S) ⊗ₖ (v : SpinCutMatrix (SpinOutside S))) := by
    let G := (1 : SpinCutMatrix S) ⊗ₖ (v : SpinCutMatrix (SpinOutside S))
    have hG : E.symm G ∈ spinCutAlgebra ((↑S : Set s)ᶜ) := spinEmbedExterior_mem S _
    have h : Commute (B j) (E.symm G) := by
      apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hG
      rintro _ ⟨x,hx,rfl|rfl⟩
      · exact hB (⟨x,hx⟩,false) (Finset.mem_univ _) j
      · exact hB (⟨x,hx⟩,true) (Finset.mem_univ _) j
    simpa only [E.apply_symm_apply] using h.map E
  choose D hD using fun j => regional_eq_tensor_one_of_commute_exterior (E (B j)) (hcomm j)
  refine ⟨D,?_⟩
  have he j : E.symm (D j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))=B j :=
    (congrArg E.symm (hD j).symm).trans (E.symm_apply_apply (B j))
  simp_rw [he]
  simpa only [Fintype.sum_prod_type,u] using hB'

end TFIMCKG
