module
public import TFIMCKG.OrderedTwoBlockColor
public import Mathlib.Logic.Equiv.Prod

/-! Independence applies to only the small internal cluster errors,
not to equality of the measured block signs or to large cluster colors. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {C E : Type*} [Fintype C]

def OrderedColorLocal (P : (C→Bool)→Prop) (S : Set C) : Prop :=
  ∀ f g,(∀ c∈S,f c=g c) → (P f↔P g)

theorem orderedClusterColorMass_and_disjoint
    (P Q : (C→Bool)→Prop) (S T : Set C) (hS : OrderedColorLocal P S)
    (hT : OrderedColorLocal Q T) (hST : Disjoint S T) :
    orderedClusterColorMass (fun f=>P f ∧ Q f)=
      orderedClusterColorMass P * orderedClusterColorMass Q := by
  classical
  let A := {c : C // c∈S}→Bool
  let B := {c : C // c∉S}→Bool
  let e : (C→Bool) ≃ A×B := Equiv.piEquivPiSubtypeProd (·∈S) (fun _=>Bool)
  let p : A→ℝ := fun a=>if P (e.symm (a,fun _=>false)) then 1 else 0
  let q : B→ℝ := fun b=>if Q (e.symm ((fun _=>false),b)) then 1 else 0
  have hP (a : A) (b : B) : (if P (e.symm (a,b)) then (1:ℝ) else 0)=p a := by
    have hLocal := hS (e.symm (a,b)) (e.symm (a,fun _=>false))
      (fun c hc=>by simp [e,Equiv.piEquivPiSubtypeProd,hc])
    simp [p,hLocal]
  have hQ (a : A) (b : B) : (if Q (e.symm (a,b)) then (1:ℝ) else 0)=q b := by
    have hLocal := hT (e.symm (a,b)) (e.symm ((fun _=>false),b)) (fun c hc=>by
      have hn : c∉S := fun h=>Set.disjoint_left.mp hST h hc
      simp [e,Equiv.piEquivPiSubtypeProd,hn])
    simp [q,hLocal]
  have hPsum : (∑ f : C→Bool,if P f then (1:ℝ) else 0)=
      (∑ a : A,p a)*(Fintype.card B : ℝ) := by
    rw [←Fintype.sum_equiv e.symm (fun f=>if P (e.symm f) then (1:ℝ) else 0)
      (fun f=>if P f then (1:ℝ) else 0) (fun _=>rfl),Fintype.sum_prod_type]
    simp_rw [hP,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_comm (Fintype.card B : ℝ),←Finset.sum_mul]
  have hQsum : (∑ f : C→Bool,if Q f then (1:ℝ) else 0)=
      (Fintype.card A : ℝ)*(∑ b : B,q b) := by
    rw [←Fintype.sum_equiv e.symm (fun f=>if Q (e.symm f) then (1:ℝ) else 0)
      (fun f=>if Q f then (1:ℝ) else 0) (fun _=>rfl),Fintype.sum_prod_type]
    simp_rw [hQ,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  have hPQsum : (∑ f : C→Bool,if P f∧Q f then (1:ℝ) else 0)=
      (∑ a : A,p a)*(∑ b : B,q b) := by
    rw [←Fintype.sum_equiv e.symm (fun f=>if P (e.symm f)∧Q (e.symm f) then (1:ℝ) else 0)
      (fun f=>if P f∧Q f then (1:ℝ) else 0) (fun _=>rfl),Fintype.sum_prod_type]
    have hBoth (a : A) (b : B) : (if P (e.symm (a,b))∧Q (e.symm (a,b))
        then (1:ℝ) else 0)=p a*q b := by
      rw [←hP a b,←hQ a b]
      by_cases hp : P (e.symm (a,b)) <;> by_cases hq : Q (e.symm (a,b)) <;> simp [hp,hq]
    simp_rw [hBoth,←Finset.mul_sum,←Finset.sum_mul]
  have hN : (2:ℝ)^Fintype.card C=(Fintype.card A : ℝ)*(Fintype.card B : ℝ) := by
    exact_mod_cast (by simpa [Fintype.card_fun,Fintype.card_prod] using Fintype.card_congr e :
      2^Fintype.card C=Fintype.card A*Fintype.card B)
  have hPQMass : orderedClusterColorMass (fun f=>P f∧Q f)=
      ((∑ a : A,p a)*(∑ b : B,q b))/(2:ℝ)^Fintype.card C := by
    unfold orderedClusterColorMass
    apply congrArg (fun t : ℝ=>t/(2:ℝ)^Fintype.card C)
    refine Eq.trans ?_ hPQsum
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : P f∧Q f <;> simp [h]
  rw [hPQMass]
  unfold orderedClusterColorMass
  rw [hPsum,hQsum,hN]
  have hA : (Fintype.card A : ℝ)≠0 := by positivity
  have hB : (Fintype.card B : ℝ)≠0 := by positivity
  field_simp
  <;> ring

theorem orderedClusterColorMass_disjoint_product (T : Finset E) (S : E→Set C)
    (P : E→(C→Bool)→Prop) (hLocal : ∀ i∈T,OrderedColorLocal (P i) (S i))
    (hDisj : ∀ i∈T,∀ j∈T,i≠j→Disjoint (S i) (S j)) :
    orderedClusterColorMass (fun f=>∀ i∈T,P i f)=∏ i∈T,orderedClusterColorMass (P i) := by
  induction T using Finset.induction_on with
  | empty =>
    unfold orderedClusterColorMass
    simp [Fintype.card_fun]
  | insert e T he ih =>
    have heS := hLocal e (Finset.mem_insert_self _ _)
    have hTL : OrderedColorLocal (fun f=>∀ i∈T,P i f) (⋃ i∈T,S i) := by
      intro f g hEq
      constructor
      · intro hg i hi
        exact (hLocal i (Finset.mem_insert_of_mem hi) f g (fun c hc=>hEq c (by exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hc⟩⟩))).mp (hg i hi)
      · intro hg i hi
        exact (hLocal i (Finset.mem_insert_of_mem hi) f g (fun c hc=>hEq c (by exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hc⟩⟩))).mpr (hg i hi)
    have hD : Disjoint (S e) (⋃ i∈T,S i) := by
      apply Set.disjoint_left.mpr
      intro c hce hT
      simp only [Set.mem_iUnion,exists_prop] at hT
      obtain ⟨i,hi,hci⟩ := hT
      exact Set.disjoint_left.mp (hDisj e (Finset.mem_insert_self _ _)
        i (Finset.mem_insert_of_mem hi) (fun eq=>he (eq.symm ▸ hi))) hce hci
    simp_rw [Finset.forall_mem_insert]
    rw [orderedClusterColorMass_and_disjoint _ _ _ _ heS hTL hD,Finset.prod_insert he]
    congr 1
    exact ih (fun i hi=>hLocal i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj=>hDisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))

end TFIMCKG
