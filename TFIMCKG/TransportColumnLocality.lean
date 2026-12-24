module
public import TFIMCKG.RegionalPauliTwirl
public import TFIMCKG.SpinInteriorTensor

/-! Rank-independent transport of rectangular operator columns from *ordinary*
locality of a reverse transport on single exterior Pauli testers. Applies
in particular when the spin register consists of two qubits per lattice site.
No complete-bounded locality estimate is assumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker CStarAlgebra
variable {n m ι s : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype ι] [Fintype s] [DecidableEq s]

omit [DecidableEq n] in
private theorem tcGram (Γ : ι→Matrix n n ℂ) :
    (regionalKrausColumn Γ)ᴴ*regionalKrausColumn Γ=∑ a,(Γ a)ᴴ*Γ a := by
  ext i j; simp [regionalKrausColumn,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply]

/-- The operator norm of a joint Kraus column is exactly invariant under
every matrix star-algebra equivalence. This is not a per-entry estimate. -/
theorem transportColumn_norm (T : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix m m ℂ) (A : ι→Matrix n n ℂ) :
    ‖regionalKrausColumn (fun j=>T (A j))‖=‖regionalKrausColumn A‖ := by
  have hs (X : Matrix n n ℂ) : T Xᴴ=(T X)ᴴ := map_star T X
  have he : T (∑j,(A j)ᴴ*A j)=∑j,(T (A j))ᴴ*T (A j) := by simp only [map_sum,map_mul,hs]
  have hh : ‖regionalKrausColumn (fun j=>T (A j))‖^2=‖regionalKrausColumn A‖^2 := by
    rw [pow_two,pow_two,←Matrix.l2_opNorm_conjTranspose_mul_self,←Matrix.l2_opNorm_conjTranspose_mul_self,
      tcGram,tcGram,←he,NonUnitalStarAlgHom.norm_map T T.injective]
  nlinarith [norm_nonneg (regionalKrausColumn A),norm_nonneg (regionalKrausColumn (fun j=>T (A j)))]

/-- If a reverse tester has an ordinary norm approximation V that commutes
with every input component, it controls the full forward column commutator. -/
theorem transportColumn_reverse_tester (T : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix m m ℂ)
    (A : ι→Matrix n n ℂ) (u : Matrix m m ℂ) (V : Matrix n n ℂ) (hV : ∀j,Commute V (A j)) :
    ‖regionalKrausColumn (fun j=>entropyColumnAd u (T (A j)))‖ ≤
      2*‖T.symm u-V‖*‖regionalKrausColumn A‖ := by
  classical
  have he (j : ι) : entropyColumnAd u (T (A j))=T (entropyColumnAd (T.symm u-V) (A j)) := by
    have hx : entropyColumnAd (T.symm u-V) (A j)=entropyColumnAd (T.symm u) (A j) := by
      simp only [entropyColumnAd,Matrix.sub_mul,Matrix.mul_sub,(hV j).eq]; abel
    rw [hx]; simp only [entropyColumnAd,map_sub,map_mul,T.apply_symm_apply]
  simp_rw [he]
  rw [transportColumn_norm]
  exact regional_column_ad_le _ _

/-- Two-step transport localization. A is first approximated by P. To obtain
a literal interior tensor approximation of the transported column on S, it
is enough to approximate the reverse dynamics of the two *scalar Pauli*
generators at each exterior qubit. In particular, summing their spatial
tails incurs no cost that depends on the Kraus index space. -/
theorem transportColumn_of_single_testers (T : Matrix n n ℂ ≃⋆ₐ[ℂ] SpinCutMatrix s)
    (A P : ι→Matrix n n ℂ) (S : Finset s) (ε : SpinOutside S→Bool→ℝ)
    (hrev : ∀(y : SpinOutside S) (k : Bool),∃ V : Matrix n n ℂ,
      (∀j,Commute V (P j)) ∧ ‖T.symm (regionalXZ y.1 k)-V‖≤ε y k) :
    ∃ B : ι→SpinCutMatrix S,
      ‖regionalKrausColumn (fun j=>T (A j)-spinEmbedInterior S (B j))‖ ≤
        ‖regionalKrausColumn (fun j=>A j-P j)‖ +
        (∑y,∑k,ε y k)*‖regionalKrausColumn P‖ := by
  classical
  obtain ⟨B,hB⟩ := spin_column_localize_of_pauli S (fun j=>T (P j))
  let E := regionalMatrixReindex (spinRegisterSplit S)
  have htest (y : SpinOutside S) (k : Bool) :
      (1/2:ℝ)*‖regionalKrausColumn (fun j=>entropyColumnAd (regionalXZ y.1 k) (T (P j)))‖≤
      ε y k*‖regionalKrausColumn P‖ := by
    obtain ⟨V,hV,he⟩ := hrev y k
    have h := (transportColumn_reverse_tester T P (regionalXZ y.1 k) V hV).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2)) (norm_nonneg _))
    linarith
  have hsum := hB.trans (Finset.sum_le_sum fun y _=>Finset.sum_le_sum (fun k _=>htest y k))
  have hmul : (∑y,∑k,ε y k*‖regionalKrausColumn P‖)=(∑y,∑k,ε y k)*‖regionalKrausColumn P‖ := by
    simp only [Finset.sum_mul]
  have hh : ‖regionalKrausColumn (fun j=>T (P j)-spinEmbedInterior S (B j))‖ ≤
      (∑y,∑k,ε y k)*‖regionalKrausColumn P‖ := by
    have heq : regionalKrausColumn (fun j=>T (P j)-spinEmbedInterior S (B j)) =
        -regionalKrausColumn (fun j=>E.symm (B j ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))-T (P j)) := by
      ext ⟨i,j⟩ m; simp only [regionalKrausColumn,Matrix.of_apply,Matrix.neg_apply,Matrix.sub_apply,neg_sub]; rfl
    rw [heq,norm_neg]
    exact hsum.trans_eq hmul
  refine ⟨B,?_⟩
  have heq : regionalKrausColumn (fun j=>T (A j)-spinEmbedInterior S (B j)) =
      regionalKrausColumn (fun j=>T (A j-P j))+
        regionalKrausColumn (fun j=>T (P j)-spinEmbedInterior S (B j)) := by
    simp only [map_sub]; ext ⟨i,j⟩ m; simp only [regionalKrausColumn,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply]; abel
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [transportColumn_norm]
  exact add_le_add le_rfl hh

end TFIMCKG
