module
public import TFIMCKG.FieldCutPlanarDualWalk
public import TFIMCKG.FieldCutPlanarBox
public import TFIMCKG.OrderedFKTemporalDefects
public import Mathlib.Algebra.Field.GeomSum
/-! Counting distinct closed crossings. The measure-level union bound
runs over finite words, rather than random sets or independent bonds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
set_option maxHeartbeats 1000000

abbrev FieldSlabWordAt (n : ℕ) := Fin n × (Fin n → FieldGridStep)

def fieldSlabWordLabels {n : ℕ} (z : FieldSlabWordAt n) : List FieldGridDualEdge :=
  fieldGridWordEdges ((z.1.val:ℤ),-1) (List.ofFn z.2)

theorem fieldSlabWordLabels_length {n : ℕ} (z : FieldSlabWordAt n) :
    (fieldSlabWordLabels z).length=n := by
  simp [fieldSlabWordLabels,fieldGridWordEdges_length]

def fieldSlabLabelsInBox (R : ℕ) (W : List FieldGridDualEdge) : Prop :=
  ∀ e∈W.toFinset, fieldBoxInside R (fieldPrimalSrc e) ∧ fieldBoxInside R (fieldPrimalDst e)

def fieldSlabWordBonds (R : ℕ) (W : List FieldGridDualEdge)
    (h : fieldSlabLabelsInBox R W) : Finset (SpinSpatialBond (2*R+1) .free) := by
  let e : {u // u∈W.toFinset} ↪ SpinSpatialBond (2*R+1) .free :=
    ⟨fun e=>fieldBoxLabelBond (R:=R) ⟨e.1,h e.1 e.2⟩,by
      intro a b he
      have hEq : (⟨a.1,h a.1 a.2⟩ : fieldBoxDualLabel R)=⟨b.1,h b.1 b.2⟩ :=
        fieldBoxLabelBond_injective R he
      exact Subtype.ext (congrArg (fun x : fieldBoxDualLabel R=> x.1) hEq)⟩
  exact W.toFinset.attach.map e

theorem fieldSlabWordBonds_card (R : ℕ) {W : List FieldGridDualEdge}
    (h : fieldSlabLabelsInBox R W) (hW : W.Nodup) :
    (fieldSlabWordBonds R W h).card=W.length := by
  rw [fieldSlabWordBonds,Finset.card_map,Finset.card_attach,List.toFinset_card_of_nodup hW]

theorem fieldSlabWordBonds_subset_univ_card (R : ℕ) {W : List FieldGridDualEdge}
    (h : fieldSlabLabelsInBox R W) (hW : W.Nodup) :
    W.length ≤ Fintype.card (SpinSpatialBond (2*R+1) .free) :=
  (fieldSlabWordBonds_card R h hW).symm.trans_le (Finset.card_le_univ _)

theorem fieldSlabWordAt_card (n : ℕ) : Fintype.card (FieldSlabWordAt n)=n*4^n := by
  have h : Fintype.card FieldGridStep=4 := by decide
  simp [FieldSlabWordAt,Fintype.card_prod,Fintype.card_fun,h]

private theorem fieldSlabPeierls_term (n : ℕ) :
    ((n:ℝ)*4^n)*((1:ℝ)/64)^n ≤ (1/8:ℝ)^n := by
  have hn : (n:ℝ) ≤ (2:ℝ)^n := by
    exact_mod_cast (show n≤2^n by
      induction n with
      | zero => decide
      | succ n ih =>
        have hp : 0 < 2^n := by positivity
        rw [pow_succ]
        omega)
  calc
    _ = (n:ℝ)*(1/16:ℝ)^n := by rw [mul_assoc,←mul_pow]; norm_num
    _ ≤ (2:ℝ)^n*(1/16:ℝ)^n := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by rw [←mul_pow]; norm_num

theorem fieldSlabPeierls_sum (K : ℕ) :
    (∑ n ∈ Finset.range K, ((n:ℝ)*4^n)*((1:ℝ)/64)^n) ≤ 1/7 := by
  cases K with
  | zero => simp
  | succ K =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero]
    calc
      _ ≤ ∑ n ∈ Finset.range K, (1/8:ℝ)^(n+1) :=
        Finset.sum_le_sum (fun i _=>fieldSlabPeierls_term (i+1))
      _ = (1/8:ℝ)*(∑ n ∈ Finset.range K, (1/8:ℝ)^n) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun n _=>pow_succ' _ _)
      _ ≤ _ := by
        rw [geom_sum_eq (by norm_num : (1/8:ℝ)≠1)]
        have h : 0≤(1/8:ℝ)^K := by positivity
        calc
          _ = (1-(1/8:ℝ)^K)/7 := by ring
          _ ≤ _ := by linarith only [h]

theorem fieldSlabPeierls_finite_count {G A : Type*} [Fintype G] [Fintype A]
    (s d : A → G) (W : A → ℝ) (hW : ∀ e, 0≤W e)
    (K : ℕ) (P : ∀ n : ℕ, FieldSlabWordAt n → (A→Bool)→Prop)
    (hm : ∀ n (i : FieldSlabWordAt n), orderedFKEventMass s d W (P n i) ≤
      ((1:ℝ)/64)^n*fkFreePartition s d W) :
    orderedFKEventMass s d W (fun a=> ∃ n < K, ∃ i : FieldSlabWordAt n, P n i a) ≤
      (1/7)*fkFreePartition s d W := by
  let I := Σ n : Fin K, FieldSlabWordAt n.val
  have h :=
    orderedFKEventMass_exists_le_sum s d W hW (Finset.univ : Finset I)
      (fun _=>True) (fun i=>P i.1.val i.2)
  have h₁ : ∀ a, (∃ n < K, ∃ i : FieldSlabWordAt n, P n i a) ↔
      True ∧ ∃ i∈(Finset.univ : Finset I), P i.1.val i.2 a := by
    intro a
    constructor
    · rintro ⟨n,hn,i,hi⟩
      exact ⟨trivial,⟨⟨⟨n,hn⟩,i⟩,Finset.mem_univ _,hi⟩⟩
    · rintro ⟨_,⟨⟨n,hn⟩,i⟩,_,hi⟩
      exact ⟨n,hn,i,hi⟩
  rw [orderedFKEventMass_congr s d W _ _ h₁]
  refine h.trans ?_
  have center : ∑ i : I, orderedFKEventMass s d W (fun a=>True ∧ P i.1.val i.2 a) ≤
      ∑ i : I, ((1:ℝ)/64)^i.1.val*fkFreePartition s d W := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [true_and] using hm i.1.val i.2
  refine center.trans ?_
  rw [←Finset.sum_mul,Fintype.sum_sigma]
  have hcard : ∀ n : Fin K, (∑ _i : FieldSlabWordAt n.val, ((1:ℝ)/64)^n.val) =
      ((n.val:ℝ)*4^n.val)*((1:ℝ)/64)^n.val := by
    intro n
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,fieldSlabWordAt_card]
    push_cast; rfl
  simp only [hcard]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => ((n:ℝ)*4^n)*((1:ℝ)/64)^n) K]
  exact mul_le_mul_of_nonneg_right (fieldSlabPeierls_sum K) (fkFreePartition_pos s d W hW).le

end TFIMCKG
