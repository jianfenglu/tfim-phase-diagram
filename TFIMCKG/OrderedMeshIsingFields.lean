module
public import TFIMCKG.OrderedSparseTiltEquilibrium
public import TFIMCKG.OrderedFiniteGHSInterpolation

/-! Remove the permanent plus ghost in the actual Trotter weight. Its
bonds become inhomogeneous site fields with each label kept, so overlaps
and repeated exit incidences are counted exactly with their 1/(M+1). -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

variable {V E H H₁ H₂ : Type} [Fintype V] [Fintype E] [Fintype H]
  [Fintype H₁] [Fintype H₂]

private theorem ordered_sum_pin_unit {A : Type} [Fintype A] (F : (A⊕Unit→Bool)→ℝ) :
    (∑ σ : A⊕Unit→Bool,if σ (.inr ()) then F σ else 0) =
      ∑ s : A→Bool,F (Sum.elim s (fun _=>true)) := by
  let e := Equiv.sumArrowEquivProdArrow A Unit Bool
  let G (s : (A→Bool)×(Unit→Bool)) : ℝ :=
    if s.2 () then F (Sum.elim s.1 s.2) else 0
  calc
    _ = ∑ r,G r := Fintype.sum_equiv e _ _ (fun σ=>by
      have he : Sum.elim (σ ∘ Sum.inl) (σ ∘ Sum.inr)=σ := by
        funext z
        cases z <;> rfl
      change (if σ (.inr ()) then F σ else 0)=
        (if σ (.inr ()) then F (Sum.elim (σ ∘ Sum.inl) (σ ∘ Sum.inr)) else 0)
      rw [he])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_eq_single (fun _ : Unit=>true)]
      · simp only [G,ite_true]
      · intro b _ hb
        have h : b ()=false := by
          cases he : b () with
          | false => rfl
          | true =>
            exfalso
            apply hb
            funext u
            cases u
            exact he
        simp only [G,h,Bool.false_eq_true,ite_false]
      · simp

def orderedMeshSiteField [DecidableEq V] (M : ℕ) (h : H→V) (B : H→ℝ)
    (z : GraphFKVertex V M) : ℝ :=
  ∑ e : H×Fin (M+1),if (h e.1,e.2)=z then B e.1/((M:ℝ)+1) else 0

omit [Fintype V] in
theorem orderedMeshSiteField_mono [DecidableEq V] (M : ℕ) (h : H→V) (B D : H→ℝ)
    (hBD : ∀ j,B j≤D j) (z : GraphFKVertex V M) :
    orderedMeshSiteField M h B z≤orderedMeshSiteField M h D z := by
  unfold orderedMeshSiteField
  apply Finset.sum_le_sum
  intro e _
  split_ifs
  · exact div_le_div_of_nonneg_right (hBD e.1) (by positivity)
  · exact le_rfl

omit [Fintype V] in
theorem orderedMeshSiteField_nonneg [DecidableEq V] (M : ℕ) (h : H→V) (B : H→ℝ)
    (hB : ∀ j,0≤B j) (z : GraphFKVertex V M) : 0≤orderedMeshSiteField M h B z := by
  unfold orderedMeshSiteField
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact div_nonneg (hB e.1) (by positivity)
  · exact le_rfl

omit [Fintype V] in
theorem orderedMeshSiteField_sum [DecidableEq V] (M : ℕ) (h : H₁→V) (d : H₂→V)
    (B : H₁→ℝ) (D : H₂→ℝ) :
    orderedMeshSiteField M (Sum.elim h d) (Sum.elim B D)=
      orderedMeshSiteField M h B+orderedMeshSiteField M d D := by
  funext z
  let F : (H₁×Fin (M+1))⊕(H₂×Fin (M+1))→ℝ := Sum.elim
    (fun p=>if (h p.1,p.2)=z then B p.1/((M:ℝ)+1) else 0)
    (fun p=>if (d p.1,p.2)=z then D p.1/((M:ℝ)+1) else 0)
  change (∑ p : (H₁⊕H₂)×Fin (M+1),_) = _
  unfold orderedMeshSiteField
  calc
    _ = ∑ p,F p := Fintype.sum_equiv (Equiv.sumProdDistrib H₁ H₂ (Fin (M+1))) _ _
      (by rintro ⟨j|j,k⟩ <;> rfl)
    _ = _ := Fintype.sum_sum_type F

private theorem orderedMeshSiteField_energy [DecidableEq V] (M : ℕ) (h : H→V)
    (B : H→ℝ) (σ : SpinConfig (GraphFKVertex V M)) :
    (∑ z,orderedMeshSiteField M h B z * spin (σ z)) =
      ∑ p : H×Fin (M+1), B p.1/((M:ℝ)+1)*spin (σ (h p.1,p.2)) := by
  unfold orderedMeshSiteField
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

private theorem orderedGhostWeight_eq_Ising [DecidableEq V] (M : ℕ) (s d : E→V)
    (h : H→V) (J : E→ℝ) (B : H→ℝ) (g : ℝ) (σ : SpinConfig (GraphFKVertex V M)) :
    fkSpinWeight (ghostTrotterSrc s h) (ghostTrotterDst d)
      (ghostTrotterStrength M J g B) (Sum.elim σ (fun _=>true)) =
      disorderedIsingWeight (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (orderedMeshSiteField M h B) σ := by
  unfold disorderedIsingWeight fkSpinWeight
  rw [Fintype.prod_sum_type]
  simp only [ghostTrotterSrc,ghostTrotterDst,ghostTrotterStrength,Sum.elim_inl,Sum.elim_inr]
  rw [orderedMeshSiteField_energy,Real.exp_sum]
  have hspin : spin true=1 := rfl
  simp only [hspin,mul_one]

theorem orderedLocalGhostMeshMean_as_Ising [DecidableEq V] (M : ℕ) (s d : E→V)
    (h : H→V) (J : E→ℝ) (B : H→ℝ) (g : ℝ) (x : V) (k : Fin (M+1)) :
    orderedLocalGhostMeshMean M s d h J B g x k =
      disorderedIsingMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (orderedMeshSiteField M h B) (fun σ=>spin (σ (x,k))) := by
  let W := disorderedIsingWeight (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
    (orderedMeshSiteField M h B)
  unfold orderedLocalGhostMeshMean
  rw [fk_ghostConnection_eq_plusMean]
  let G := fkSpinWeight (ghostTrotterSrc s h) (ghostTrotterDst d) (ghostTrotterStrength M J g B)
  let F (σ : GhostTrotterVertex V M→Bool) := spin (σ (.inl (x,k)))*G σ
  have hN := ordered_sum_pin_unit F
  have hD := ordered_sum_pin_unit G
  have hRatio := congrArg₂ (·/·) hN hD
  have hUniv {S : Type} (e₁ e₂ : Fintype S) (f : S→ℝ) :
      (∑ z ∈ @Finset.univ S e₁,f z)=(∑ z ∈ @Finset.univ S e₂,f z) := by
    rw [Subsingleton.elim e₁ e₂]
  refine Eq.trans ?_ (Eq.trans hRatio ?_)
  · apply congrArg₂ (·/·)
    · exact hUniv _ _ (fun σ : GhostTrotterVertex V M→Bool=>if σ (.inr ()) then F σ else 0)
    · exact hUniv _ _ (fun σ : GhostTrotterVertex V M→Bool=>if σ (.inr ()) then G σ else 0)
  have hN' (σ : SpinConfig (GraphFKVertex V M)) :
      F (Sum.elim σ (fun _=>true))=spin (σ (x,k))*W σ :=
    congrArg (spin (σ (x,k))*·) (orderedGhostWeight_eq_Ising M s d h J B g σ)
  have hD' (σ : SpinConfig (GraphFKVertex V M)) :
      G (Sum.elim σ (fun _=>true))=W σ :=
    orderedGhostWeight_eq_Ising M s d h J B g σ
  simp_rw [hN',hD']
  have hStd : (∑ σ,spin (σ (x,k))*W σ)/(∑ σ,W σ)=disorderedLawMean (disorderedSpinNormalized W)
      (fun σ=>spin (σ (x,k))) := by
    unfold disorderedLawMean disorderedSpinNormalized
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  refine Eq.trans ?_ hStd
  apply congrArg₂ (·/·)
  · exact hUniv _ _ (fun σ : SpinConfig (GraphFKVertex V M)=>spin (σ (x,k))*W σ)
  · exact hUniv _ _ W

end TFIMCKG
