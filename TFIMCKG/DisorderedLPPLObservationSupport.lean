module
public import TFIMCKG.DisorderedLPPLFiniteCases
public import TFIMCKG.DisorderedLPPLGeometry
/-! The two-step observed register is literally the direct physical
support A⊆U. Padding the actual support by more sites is allowed and
costs neither operator norm nor a boundary hypothesis. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Kronecker Matrix Matrix.Norms.L2Operator

variable {N : ℕ}

def disorderedUnobservedSet (A U : Finset (Site N)) : Finset U :=
  Finset.univ.filter (fun u : U=>u.1∉A)

theorem disorderedUnobservedSet_mem (A U : Finset (Site N)) (u : U) :
    u∈disorderedUnobservedSet A U ↔ u.1∉A := by
  simp [disorderedUnobservedSet]

theorem disorderedObservationSites_unobserved (A U : Finset (Site N)) (hAU : A⊆U) :
    disorderedObservationSites U (disorderedUnobservedSet A U)=A := by
  ext a
  unfold disorderedObservationSites
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hP : u∉disorderedUnobservedSet A U := by simpa using hu
    by_contra h
    exact hP ((disorderedUnobservedSet_mem A U u).2 h)
  · intro ha
    refine ⟨⟨a,hAU ha⟩,?_ ,rfl⟩
    simp [disorderedUnobservedSet_mem,ha]

def disorderedObservedSiteEquiv (A U : Finset (Site N)) (hAU : A⊆U) :
    SpinOutside (disorderedUnobservedSet A U) ≃ A where
  toFun x := ⟨x.1.1,by
    by_contra h
    exact x.2 ((disorderedUnobservedSet_mem A U x.1).2 h)⟩
  invFun a := ⟨⟨a.1,hAU a.2⟩,by simp [disorderedUnobservedSet_mem,a.2]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

def disorderedObservedConfigEquiv (A U : Finset (Site N)) (hAU : A⊆U) :
    SpinConfig (SpinOutside (disorderedUnobservedSet A U)) ≃ SpinConfig A where
  toFun s x := s ((disorderedObservedSiteEquiv A U hAU).symm x)
  invFun s x := s (disorderedObservedSiteEquiv A U hAU x)
  left_inv s := by funext x; simp
  right_inv s := by funext x; simp

set_option maxHeartbeats 500000 in
theorem disorderedNestedObservation_direct (A U : Finset (Site N)) (hAU : A⊆U)
    (O : SpinCutMatrix A) :
    let P := disorderedUnobservedSet A U
    let e := disorderedObservedConfigEquiv A U hAU
    disorderedNestedObservation U P (exteriorRegisterReindex e.symm O)=spinEmbedInterior A O := by
  intro P e
  unfold disorderedNestedObservation
  ext s t
  let su := (spinRegisterSplit U s).1
  let tu := (spinRegisterSplit U t).1
  let sw := (spinRegisterSplit P su).1
  let tw := (spinRegisterSplit P tu).1
  let sa := (spinRegisterSplit P su).2
  let ta := (spinRegisterSplit P tu).2
  let sc := (spinRegisterSplit U s).2
  let tc := (spinRegisterSplit U t).2
  let sl := (spinRegisterSplit A s).2
  let tl := (spinRegisterSplit A t).2
  have hsplit : sw=tw ∧ sc=tc ↔ sl=tl := by
    constructor
    · rintro ⟨hw,hc⟩
      funext x
      by_cases hu : x.1∈U
      · let u : U := ⟨x.1,hu⟩
        let p : P := ⟨u,(disorderedUnobservedSet_mem A U u).2 x.2⟩
        exact congrFun hw p
      · let c : SpinOutside U := ⟨x.1,hu⟩
        exact congrFun hc c
    · intro h
      constructor
      · funext p
        let a : SpinOutside A := ⟨p.1.1,(disorderedUnobservedSet_mem A U p.1).1 p.2⟩
        exact congrFun h a
      · funext c
        let a : SpinOutside A := ⟨c.1,fun h=>c.2 (hAU h)⟩
        exact congrFun h a
  have hs : e sa=(spinRegisterSplit A s).1 := by
    funext x
    rfl
  have ht : e ta=(spinRegisterSplit A t).1 := by
    funext x
    rfl
  rw [spinEmbedInterior_entries,Matrix.kronecker_apply,spinEmbedExterior_entries,
    Matrix.kronecker_apply,exteriorRegisterReindex_apply,spinEmbedInterior_entries,Matrix.kronecker_apply]
  change ((1:SpinCutMatrix P) sw tw*O (e sa) (e ta))*
    (1:SpinCutMatrix (SpinOutside U)) sc tc =
    O (spinRegisterSplit A s).1 (spinRegisterSplit A t).1*(1:SpinCutMatrix (SpinOutside A)) sl tl
  rw [hs,ht]
  by_cases hw : sw=tw <;> by_cases hc : sc=tc
  · have h := hsplit.mp ⟨hw,hc⟩
    simp [Matrix.one_apply,hw,hc,h]
  · have h : sl≠tl := fun h=>(hc (hsplit.mpr h).2)
    simp [Matrix.one_apply,hw,hc,h]
  · have h : sl≠tl := fun h=>(hw (hsplit.mpr h).1)
    simp [Matrix.one_apply,hw,hc,h]
  · have h : sl≠tl := fun h=>(hc (hsplit.mpr h).2)
    simp [hw,hc,h]

theorem disorderedNestedObservation_of_support (A U : Finset (Site N)) (hAU : A⊆U)
    (X : SpinCutMatrix (Site N)) (hX : X∈spinCutAlgebra (A:Set (Site N))) :
    ∃ O : SpinCutMatrix (SpinOutside (disorderedUnobservedSet A U)),
      disorderedNestedObservation U (disorderedUnobservedSet A U) O=X ∧ ‖O‖=‖X‖ := by
  rw [←spinEmbedInterior_range] at hX
  obtain ⟨Y,hY⟩ := hX
  let e := disorderedObservedConfigEquiv A U hAU
  let O := exteriorRegisterReindex e.symm Y
  have hO : disorderedNestedObservation U (disorderedUnobservedSet A U) O=X :=
    (disorderedNestedObservation_direct A U hAU Y).trans hY
  exact ⟨O,hO,(disorderedNestedObservation_norm U (disorderedUnobservedSet A U) O).symm.trans
    (congrArg norm hO)⟩

end TFIMCKG
