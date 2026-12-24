module
public import TFIMCKG.FieldCutShortSlabPeierlsWords
public import TFIMCKG.FieldCutShortSlabSpatialCluster
public import TFIMCKG.FieldCutShortSlabPeierlsEnergy
public import TFIMCKG.FieldCutShortSlabOrder
/-! Existence of an ordered point at every fixed finite transverse
field. The proof uses actual correlated short-slab Trotter bonds, finite
dual crossings, and the mesh/volume/positive-field limits in this order. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical Topology

def fieldSlabWordClosed {R M n : ℕ} (m : ℕ) (i : FieldSlabWordAt n)
    (w : FieldSlabBoxEdges R M→Bool) : Prop :=
  (fieldSlabWordLabels i).Nodup ∧ ∃ h : fieldSlabLabelsInBox R (fieldSlabWordLabels i),
    ∀ e ∈ fieldSlabWordBonds R (fieldSlabWordLabels i) h,
      ¬fieldSlabCoarseGood m spinSpatialSrc spinSpatialDst e w

private theorem fieldSlabCut_bond_closed {R M : ℕ} (m : ℕ) (w : FieldSlabBoxEdges R M→Bool)
    (e : fieldBoxDualLabel R) (he : e.1∈fieldDualBoundary (fieldSlabBoxComponent m w)) :
    ¬fieldSlabCoarseGood m spinSpatialSrc spinSpatialDst (fieldBoxLabelBond e) w := by
  let E := fieldBoxLabelBond e
  let A := fieldBoxLabelSrc e
  let B := fieldBoxLabelDst e
  have hA : fieldBoxChart R A = fieldPrimalSrc e.1 :=
    fieldBoxChart_unchart R _ e.2.1
  have hB : fieldBoxChart R B = fieldPrimalDst e.1 :=
    fieldBoxChart_unchart R _ e.2.2
  have hAB : A≠B := fun h=>fieldPrimal_distinct e.1 (hA.symm.trans ((congrArg (fieldBoxChart R) h).trans hB))
  intro hGood
  have hEq : fieldSlabBoxConnected m w (spinSpatialSrc E) ↔ fieldSlabBoxConnected m w (spinSpatialDst E) := by
    have h : fkIntrinsicConnected spinSpatialSrc spinSpatialDst
        (fieldSlabCoarseOpen m spinSpatialSrc spinSpatialDst w) (spinSpatialSrc E) (spinSpatialDst E) :=
      Relation.EqvGen.rel _ _ ⟨E,decide_eq_true hGood,rfl,rfl⟩
    exact ⟨fun H=>Relation.EqvGen.trans _ _ _ H h,fun H=>
      Relation.EqvGen.trans _ _ _ H (Relation.EqvGen.symm _ _ h)⟩
  have hh : ({A,B}:Finset _) = {spinSpatialSrc E,spinSpatialDst E} :=
    fkSpatialEdgePair_unordered E
  have hs : A=spinSpatialSrc E ∨ A=spinSpatialDst E := by
    have h : A∈({spinSpatialSrc E,spinSpatialDst E}:Finset _) := hh ▸ Finset.mem_insert_self A {B}
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h
  have hd : B=spinSpatialSrc E ∨ B=spinSpatialDst E := by
    have h : B∈({spinSpatialSrc E,spinSpatialDst E}:Finset _) :=
      hh ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h
  have hAB' : fieldSlabBoxConnected m w A ↔ fieldSlabBoxConnected m w B := by
    rcases hs with hA|hA <;> rcases hd with hB|hB
    · exact False.elim (hAB (hA.trans hB.symm))
    · rw [hA,hB]; exact hEq
    · rw [hA,hB]; exact hEq.symm
    · exact False.elim (hAB (hA.trans hB.symm))
  have hc := fieldDualBoundary_primal_cut _ _ he
  rw [←hA,←hB,fieldSlabBoxComponent_mem,fieldSlabBoxComponent_mem] at hc
  exact hc.elim (fun H=>H.2 (hAB'.mp H.1)) (fun H=>H.1 (hAB'.mpr H.2))

theorem fieldSlabSmall_has_closed_word {R M : ℕ} (m : ℕ) (w : FieldSlabBoxEdges R M→Bool)
    (hsmall : (fieldSlabConnectedRods m spinSpatialSrc spinSpatialDst (criticalBoxCenter R) w).card<R) :
    ∃ n < Fintype.card (SpinSpatialBond (2*R+1) .free)+1,
      ∃ i : FieldSlabWordAt n, fieldSlabWordClosed m i w := by
  let P := fieldSlabBoxComponent m w
  have hInt {z} (hz : z∈P) : fieldBoxInterior R z := fieldSlabBoxComponent_interior m w hsmall hz
  have hR (j : ℕ) (hj : R≤j) : ((j:ℤ),0)∉P := by
    intro h
    have H := (hInt h).2.1
    omega
  obtain ⟨n,i,u,hNod,hcut⟩ := fieldDualBoundary_has_word (fieldSlabBoxComponent_center m w) R hR
  let Z : FieldSlabWordAt n := (i,u)
  have hNod : (fieldSlabWordLabels Z).Nodup := hNod
  have hcut : (fieldSlabWordLabels Z).toFinset ⊆ fieldDualBoundary P := hcut
  have hValid : fieldSlabLabelsInBox R (fieldSlabWordLabels Z) := by
    intro e he
    apply fieldPrimalCut_inside
    rcases fieldDualBoundary_primal_cut P e (hcut he) with h | h
    · exact Or.inl (hInt h.1)
    · exact Or.inr (hInt h.2)
  have hN := fieldSlabWordBonds_subset_univ_card R hValid hNod
  rw [fieldSlabWordLabels_length] at hN
  refine ⟨n,by omega,Z,hNod,hValid,?_⟩
  intro e he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
  exact fieldSlabCut_bond_closed m w ⟨f.1,hValid f.1 f.2⟩ (hcut f.2)

theorem fieldSlabSpatialClusterMass_half (R M N : ℕ) (K g v : ℝ) (hN : 2≤N)
    (hM : 2*N≤M+1) (hK : 0≤K) (hg : 0<g) (hv : 0≤v)
    (hRate : let δ := (fieldSlabCut M N:ℝ)/((M:ℝ)+1)
      1-((1:ℝ)/64)^8≤(1-Real.exp (-(K*δ)))*(Real.exp (-2*g*δ)*Real.exp (-2*g*δ))) :
    (1/2:ℝ) ≤ fieldSlabSpatialClusterMass R M N K g v := by
  let L := 2*R+1
  let m := fieldSlabCut M N
  let s := spinSpatialSrc (L:=L) (b:=.free)
  let d := spinSpatialDst (L:=L) (b:=.free)
  let src := ghostTrotterSrc (n:=M) s (id : Site L→Site L)
  let dst := ghostTrotterDst (H:=Site L) (n:=M) d
  let W := ghostTrotterStrength M (V:=Site L) (fun _ : SpinSpatialBond L .free=>K) g (fun _ : Site L=>v)
  let Q := fun w=>R≤(fieldSlabConnectedRods (M:=M) m s d (criticalBoxCenter R) w).card
  let mass := orderedFKEventMass src dst W
  let Z := fkFreePartition src dst W
  have hW : ∀ e, 0≤W e := fieldSlabGhostCoupling_nonneg M _ _ g hg (fun _=>hK) (fun _=>hv)
  have hZ : 0<Z := fkFreePartition_pos src dst W hW
  have hm : m≤M+1 := (fieldSlabCut_le hN).trans (by omega)
  have hWord n (i : FieldSlabWordAt n) : mass (fieldSlabWordClosed m i) ≤ ((1:ℝ)/64)^n*Z := by
    by_cases hex : ((fieldSlabWordLabels i).Nodup ∧ fieldSlabLabelsInBox R (fieldSlabWordLabels i))
    · obtain ⟨hNod,hValid⟩ := hex
      refine (orderedFKEventMass_mono src dst W hW (Q:=fun w=>
        ∀ e∈fieldSlabWordBonds R (fieldSlabWordLabels i) hValid, ¬fieldSlabCoarseGood m s d e w)
          (by rintro w ⟨_,h,hc⟩; exact hc)).trans ?_
      have hB := fieldSlabPeierls_all_closed L M m K g v (1/64) hm hK hg hv (by norm_num) (by norm_num)
        hRate (fieldSlabWordBonds R (fieldSlabWordLabels i) hValid)
      rw [fieldSlabWordBonds_card R hValid hNod,fieldSlabWordLabels_length] at hB
      exact hB
    · have he : mass (fieldSlabWordClosed m i) = 0 := by
        unfold mass orderedFKEventMass
        exact Finset.sum_eq_zero (fun w _=>ite_eq_right (fun h=>hex ⟨h.1,h.2.choose⟩))
      rw [he]
      positivity
  have hBad : mass (fun w=>¬Q w) ≤ (1/7)*Z := by
    refine (orderedFKEventMass_mono src dst W hW (fun w hw=>fieldSlabSmall_has_closed_word m w (Nat.lt_of_not_ge hw))).trans ?_
    exact fieldSlabPeierls_finite_count src dst W hW _ (fun _ i=>fieldSlabWordClosed m i) hWord
  have hSplit : Z = mass Q + mass (fun w=>¬Q w) := by
    simpa only [mass,Z,true_and,orderedFKEventMass_true_partition] using
      (orderedFKEventMass_split src dst W (fun _=>True) Q)
  change (1/2:ℝ) ≤ mass Q / Z
  apply (le_div_iff₀ hZ).mpr
  linarith

/-- No spatial-mixing or external order premise is needed to show a
finite fixed-field order threshold for open boxes. -/
theorem tfim_thermalOrderedSet_nonempty (g : ℝ) (hg : 0≤g) : (thermalOrderedSet g).Nonempty := by
  have hpos (g : ℝ) (hg' : 0<g) : (thermalOrderedSet g).Nonempty := by
    obtain ⟨N,K,hN,hK,hRate⟩ := fieldSlabCoarse_uniform_parameters (η:=((1:ℝ)/64)^8)
      hg'.le (by norm_num) (by norm_num)
    refine ⟨K,tfim_thermalOrdered_of_shortSlab_mass hN hK.le hg' (c:=1/2) (by norm_num) ?_⟩
    intro R v hv
    filter_upwards [eventually_ge_atTop (2*N)] with M hM
    exact fieldSlabSpatialClusterMass_half R M N K g v hN (by omega) hK.le hg' hv.le (hRate M (by omega))
  obtain rfl | hg := hg.eq_or_lt
  · obtain ⟨K,hK⟩ := hpos 1 (by norm_num)
    exact ⟨K,thermalOrdered_field_subset (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1)
        (fun _ hK=>⟨_,tfimThermalMagnetization_limit hK le_rfl⟩) hK⟩
  · exact hpos g hg

end TFIMCKG
