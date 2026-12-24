module
public import TFIMCKG.DisorderedBGFiniteEnvelope
public import TFIMCKG.DisorderedPhysicalGridInfluence
public import TFIMCKG.FieldCutDomainMonotonicity
/-! Exact finite free zero-field domain comparison for any embedded
punctured patch, with the original fixed-volume FK trace convention and
an arbitrary imaginary-time offset. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

theorem disorderedZeroTwoPoint_eq_FK {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E→V) (J : E→ℝ) (x y : V) :
    disorderedIsingZeroTwoPoint src dst J x y=fkConnectionProb src dst J x y := by
  unfold disorderedIsingZeroTwoPoint disorderedIsingMean disorderedLawMean disorderedSpinNormalized
  have h (s : SpinConfig V) : disorderedIsingWeight src dst J (fun _=>0) s=fkSpinWeight src dst J s := by
    simp [disorderedIsingWeight]
  simp_rw [h,div_mul_eq_mul_div,←Finset.sum_div]
  unfold fkConnectionProb
  rw [←fkFreeSpin_twoPoint_eq_connection]
  congr 1
  · exact Finset.sum_congr (by ext s; simp) (fun _ _=>mul_comm _ _)
  · exact Finset.sum_congr (by ext s; simp) (fun _ _=>rfl)

theorem disorderedTimeCoupling_eq_fk (g : ℝ) (hg : 0<g) (n : ℕ) :
    disorderedTimeCoupling (g/((n+1:ℕ):ℝ)) =
      -(Real.log (Real.tanh (g/((n+1:ℕ):ℝ))))/2 := by
  let δ := g/((n+1:ℕ):ℝ)
  have hδ : 0<δ := by dsimp [δ]; positivity
  change disorderedTimeCoupling δ = -Real.log (Real.tanh δ)/2
  rw [disorderedTimeCoupling,Real.tanh_eq_sinh_div_cosh,
    Real.log_div (Real.sinh_pos_iff.mpr hδ).ne' (Real.cosh_pos _).ne']
  ring

theorem disorderedFKTime_shift (L n : ℕ) (b : Boundary) (K g : ℝ)
    (x y : Site L) (s t d : Fin (n+1)) :
    fkConnectionProb (fkTrotterSrc (M:=n) (b:=b)) fkTrotterDst (fkTrotterCoupling K g) (x,s) (y,t)=
      fkConnectionProb (fkTrotterSrc (M:=n) (b:=b)) fkTrotterDst (fkTrotterCoupling K g) (x,s+d) (y,t+d) := by
  let ev := Equiv.prodCongr (Equiv.refl (Site L)) (Equiv.addRight d)
  let ee : FKTrotterEdge L n b ≃ FKTrotterEdge L n b :=
    Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight d)) ev
  refine fkFreeConnection_iso ev ee _ _ _ _ _ _ ?_ ?_ (x,s) (y,t)
  · rintro (⟨e,u⟩|⟨z,u⟩) <;> rfl
  · rintro (⟨e,u⟩|⟨z,u⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · left
      refine ⟨rfl,?_⟩
      change (z,u+1+d)=(z,u+d+1)
      congr 1
      ac_rfl

theorem disorderedPhysicalZeroPoint_le_box {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (L n : ℕ) (b : Boundary) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (src dst : E→V) (a : V↪Site L) (e : E↪{z // z∈bonds L b})
    (he : ∀ z,
      (a (src z)=(fkSpatialEdgePair (e z)).1 ∧ a (dst z)=(fkSpatialEdgePair (e z)).2)∨
      (a (src z)=(fkSpatialEdgePair (e z)).2 ∧ a (dst z)=(fkSpatialEdgePair (e z)).1))
    (x y : V) (s t : Fin (n+1)) :
    disorderedIsingZeroTwoPoint (disorderedTrotterSource (N:=n+1) src) (disorderedTrotterTarget dst)
      (disorderedTrotterCoupling (fun _=>K/((n+1:ℕ):ℝ)) (g/((n+1:ℕ):ℝ))) (s,x) (t,y) ≤
      fkCriticalMeshCorrelation L n b K g (a x) (a y) (t-s) := by
  let et : Fin (n+1)↪Fin (n+1) := Function.Embedding.refl _
  let ev : Fin (n+1)×V↪FKTrotterVertex L n :=
    (Equiv.prodComm _ _).toEmbedding.trans (a.prodMap et)
  let ee : DisorderedTrotterEdge V E (n+1)↪FKTrotterEdge L n b :=
    ((Equiv.prodComm _ _).toEmbedding.trans (e.prodMap et)).sumMap ev
  rw [disorderedZeroTwoPoint_eq_FK]
  apply (fieldCut_FK_embedding ev ee _ _ _ _ _ _ (fkTrotterCoupling_nonneg hK hg) ?_ ?_ (s,x) (t,y)).trans_eq
  · change fkConnectionProb _ _ _ (a x,s) (a y,t) = _
    have h := disorderedFKTime_shift L n b K g (a x) (a y) s t (-s)
    rw [add_neg_cancel,←sub_eq_add_neg] at h
    exact h
  · rintro (⟨u,z⟩|⟨u,z⟩)
    · rfl
    · exact disorderedTimeCoupling_eq_fk g hg n
  · rintro (⟨u,z⟩|⟨u,z⟩)
    · rcases he z with ⟨hs,hd⟩|⟨hs,hd⟩
      · exact Or.inl ⟨congrArg (fun q=>(q,u)) hs,congrArg (fun q=>(q,u)) hd⟩
      · exact Or.inr ⟨congrArg (fun q=>(q,u)) hs,congrArg (fun q=>(q,u)) hd⟩
    · exact Or.inl ⟨rfl,rfl⟩

end TFIMCKG
