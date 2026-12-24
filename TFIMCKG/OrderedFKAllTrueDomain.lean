module
public import TFIMCKG.OrderedFKAllTrueClusterHit
public import TFIMCKG.DisorderedIsingBoundaryResponse

/-! The true marked spin event is domain-monotone under free walls,
even though adding edges does not stochastically increase the whole
zero-field spin law in coordinate order. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V W E F : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

theorem orderedFKHitCluster_card_embedding
    (ev : V↪W) (ee : E↪F) (s d : E→V) (S D : F→W)
    (hi : ∀ e,(ev (s e)=S (ee e) ∧ ev (d e)=D (ee e)) ∨
      (ev (s e)=D (ee e) ∧ ev (d e)=S (ee e)))
    (ω : F→Bool) (P : Set V) :
    Nat.card (OrderedFKHitCluster S D ω (ev '' P)) ≤
      Nat.card (OrderedFKHitCluster s d (ω∘ee) P) := by
  let Q := Quotient (fkClusterSetoid s d (ω∘ee))
  let Q' := Quotient (fkClusterSetoid S D ω)
  have hConn {x y : V} (h : fkIntrinsicConnected s d (ω∘ee) x y) :
      fkIntrinsicConnected S D ω (ev x) (ev y) := by
    induction h with
    | rel x y h =>
      obtain ⟨e,he,rfl,rfl⟩ := h
      rcases hi e with hd|hr
      · exact Relation.EqvGen.rel _ _ ⟨ee e,he,hd.1.symm,hd.2.symm⟩
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨ee e,he,hr.2.symm,hr.1.symm⟩)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y h ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z h₁ h₂ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  let p : Q→Q' := Quotient.map ev (fun _ _ h=>hConn h)
  let π : OrderedFKHitCluster s d (ω∘ee) P→OrderedFKHitCluster S D ω (ev '' P) := fun q=>
    ⟨p q.1,by
      obtain ⟨x,hx,hq⟩ := q.2
      exact ⟨ev x,⟨x,hx,rfl⟩,congrArg p hq⟩⟩
  have hs : Function.Surjective π := by
    rintro ⟨q,hq⟩
    obtain ⟨y,⟨x,hx,rfl⟩,rfl⟩ := hq
    exact ⟨⟨Quotient.mk _ x,⟨x,hx,rfl⟩⟩,rfl⟩
  let _ : Finite (OrderedFKHitCluster s d (ω∘ee) P) := by unfold OrderedFKHitCluster; infer_instance
  exact Nat.card_le_card_of_surjective π hs

private theorem orderedFKFreeAverage_one_sub (s d : E→V) (J : E→ℝ)
    (hJ : ∀ e,0≤J e) (G : (E→Bool)→ℝ) :
    fkFreeAverage s d J (fun a=>1-G a)=1-fkFreeAverage s d J G := by
  unfold fkFreeAverage
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,sub_div]
  congr 1
  exact div_self (fkFreePartition_pos s d J hJ).ne'

theorem orderedFKFreeAverage_allTrue_embedding
    (ev : V↪W) (ee : E↪F) (s d : E→V) (S D : F→W) (J : E→ℝ) (K : F→ℝ)
    (hK : ∀ e,0≤K e) (hJ : ∀ e,J e=K (ee e))
    (hi : ∀ e,(ev (s e)=S (ee e) ∧ ev (d e)=D (ee e)) ∨
      (ev (s e)=D (ee e) ∧ ev (d e)=S (ee e)))
    (P : Set V) :
    fkFreeAverage s d J (fun ω=>orderedFKAllTrueColorProbability s d ω P) ≤
      fkFreeAverage S D K (fun ω=>orderedFKAllTrueColorProbability S D ω (ev '' P)) := by
  let A := fun ω=>orderedFKAllTrueColorProbability s d ω P
  have hA : Monotone A := orderedFKAllTrueColorProbability_monotone s d P
  have hB (ω : E→Bool) : 1-A ω≤1 := sub_le_self _ (by unfold A orderedFKAllTrueColorProbability; positivity)
  have h := orderedFKAverage_injective_decreasing ev ee s d S D J K hi hJ hK
    (fun ω=>1-A ω) (fun a b hab=>sub_le_sub_left (hA hab) 1) hB
  change fkFreeAverage S D K (fun ω=>1-A (ω∘ee))≤fkFreeAverage s d J (fun ω=>1-A ω) at h
  rw [orderedFKFreeAverage_one_sub S D K hK,
    orderedFKFreeAverage_one_sub s d J (fun e=>hJ e ▸ hK (ee e))] at h
  have h0 : fkFreeAverage s d J A≤fkFreeAverage S D K (fun ω=>A (ω∘ee)) := by
    linarith only [h]
  apply h0.trans
  unfold fkFreeAverage
  apply div_le_div_of_nonneg_right _ (fkFreePartition_pos S D K hK).le
  apply Finset.sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (fkFreeBondMarginal_nonneg S D K hK ω)
  unfold A orderedFKAllTrueColorProbability
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (orderedFKHitCluster_card_embedding ev ee s d S D hi ω P)

theorem orderedIsingNoField_allTrue_eq_FK
    [DecidableEq V] (s d : E→V) (J : E→ℝ) (P : Finset V) :
    disorderedIsingMean s d J (fun _=>0) (fun a=>if ∀ x∈P,a x=true then 1 else 0)=
    fkFreeAverage s d J (fun ω=>orderedFKAllTrueColorProbability s d ω (P : Set V)) := by
  unfold disorderedIsingMean disorderedLawMean disorderedSpinNormalized
  have he (a : SpinConfig V) : disorderedIsingWeight s d J (fun _=>0) a=fkSpinWeight s d J a := by
    simp [disorderedIsingWeight]
  simp_rw [he,div_mul_eq_mul_div,←Finset.sum_div]
  rw [←orderedFKFreeAverage_allTrue_eq]
  congr 1
  · exact Finset.sum_congr (by ext a; simp) (fun a _=>by split_ifs <;> ring)
  · exact Finset.sum_congr (by ext a; simp) (fun _ _=>rfl)

theorem orderedIsingNoField_allTrue_embedding
    [DecidableEq V] [DecidableEq W] (ev : V↪W) (ee : E↪F)
    (s d : E→V) (S D : F→W) (J : E→ℝ) (K : F→ℝ)
    (hK : ∀ e,0≤K e) (hJ : ∀ e,J e=K (ee e))
    (hi : ∀ e,(ev (s e)=S (ee e) ∧ ev (d e)=D (ee e)) ∨
      (ev (s e)=D (ee e) ∧ ev (d e)=S (ee e))) (P : Finset V) :
    disorderedIsingMean s d J (fun _=>0) (fun a=>if ∀ x∈P,a x=true then 1 else 0) ≤
    disorderedIsingMean S D K (fun _=>0) (fun a=>if ∀ x∈P.image ev,a x=true then 1 else 0) := by
  rw [orderedIsingNoField_allTrue_eq_FK,orderedIsingNoField_allTrue_eq_FK,Finset.coe_image]
  exact orderedFKFreeAverage_allTrue_embedding ev ee s d S D J K hK hJ hi (P : Set V)

end TFIMCKG
