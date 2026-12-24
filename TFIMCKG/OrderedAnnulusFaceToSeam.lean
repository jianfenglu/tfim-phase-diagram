module
public import TFIMCKG.OrderedAnnulusSeamRateLimit
public import TFIMCKG.OrderedFKFaceFiniteExterior
public import TFIMCKG.OrderedAnnulusNormalizeStopping

/-! A free collared face arm pays for a polynomially likely seam
pair. The spatial endpoints, not the time cells, are union-bounded. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology
set_option maxHeartbeats 850000

section FixedMesh
variable {V E : Type*} [Fintype V] [Fintype E] [Nonempty V]

private def orderedAnnulusTargetTime {M : ℕ} (s d : E → V) (x y : V)
    (w : GraphFKEdge V E M → Bool) : Prop :=
  ∃ t : Fin (M+1), fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) w (x,0) (y,t)

private theorem orderedAnnulusTargetTime_mono {M : ℕ} (s d : E → V) (x y : V)
    {a b : GraphFKEdge V E M → Bool} (hab : a≤b) :
    orderedAnnulusTargetTime s d x y a → orderedAnnulusTargetTime s d x y b := by
  rintro ⟨t,h⟩
  exact ⟨t,fkIntrinsicConnected_mono hab h⟩

private theorem orderedAnnulusTargetClear_mono {M : ℕ} (y : V)
    {a b : GraphFKEdge V E M → Bool} (hab : a≤b) :
    orderedMeshClearColumn a y → orderedMeshClearColumn b y := by
  intro h t
  have hb := hab (.inr (y,t))
  rw [h t] at hb
  cases he : b (.inr (y,t))
  · exact False.elim ((by decide : ¬((true:Bool)≤false)) (he ▸ hb))
  · rfl

theorem orderedAnnulusFace_to_meshSeam (M : ℕ) (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g) (A B : V → Prop)
    (hFace : orderedMeshFaceArmFailure s d J g A B M≤1/2) :
    ∃ x y : V, A x ∧ B y ∧
      Real.exp (-2*g)/(4*(Fintype.card (V×V):ℝ))≤orderedAnnulusMeshSeamRate s d J g x y M := by
  let src := graphFKSrc (M:=M) s
  let dst := graphFKDst (M:=M) d
  let Q := graphFKCoupling (V:=V) M J g
  let W := fkFreeBondMarginal src dst Q
  let Z := fkFreePartition src dst Q
  let I : Finset (V×V) := Finset.univ.filter (fun z => A z.1 ∧ B z.2)
  let P (z : V×V) := orderedAnnulusTargetTime (M:=M) s d z.1 z.2
  let H := orderedMeshFaceArmAsCross (M:=M) s d A B
  let C : ℝ := Fintype.card (V×V)
  let q := Real.exp (-2*g)
  let r := 1/(4*C)
  have hQ : ∀ e,0≤Q e := graphFKCoupling_nonneg M J g hg hJ
  have hW : ∀ a,0≤W a := fkFreeBondMarginal_nonneg src dst Q hQ
  have hZ : 0<Z := fkFreePartition_pos src dst Q hQ
  have hC : 0<C := by unfold C; exact_mod_cast Fintype.card_pos
  have hr : 0≤r := by unfold r; positivity
  have hq : 0<q := Real.exp_pos _
  have hHZ : 1/2 ≤ orderedFKWeightedEvent W H := by
    have hc := orderedFKWeightedEvent_complement W hZ.ne' H
    rw [show W=fkFreeBondMarginal src dst Q from rfl,orderedFKWeightedEvent_eq_average] at hc
    have he : fkFreeAverage src dst Q (fun a => @ite ℝ (¬H a) (Classical.propDecidable _) 1 0) =
        orderedMeshFaceArmFailure s d J g A B M := by
      unfold orderedMeshFaceArmFailure
      apply congrArg (fkFreeAverage src dst Q)
      funext w
      by_cases hw : H w <;> simp [H] at hw <;> simp [H,hw]
    rw [he] at hc
    linarith only [hc,hFace]
  have hFaceSub (w) (hw : H w) : ∃ z∈I,P z w := by
    obtain ⟨x,hA,_,⟨y,t⟩,hB,hPath⟩ := (orderedMeshFaceArmAsCross_iff_seam s d A B w).mp hw
    exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA,hB⟩,t,hPath⟩
  have hUnion : orderedFKWeightedEvent W H ≤ ∑ z∈I,orderedFKWeightedEvent W (P z) := by
    have h₁ := orderedFKEventMass_mono src dst Q hQ (Q:=fun w => True ∧ ∃ z∈I,P z w)
      (fun w hw => ⟨trivial,hFaceSub w hw⟩)
    have h₂ := orderedFKEventMass_exists_le_sum src dst Q hQ I (fun _ => True) P
    have h₃ := h₁.trans h₂
    simp only [true_and,orderedFKEventMass_eq_weighted_mulZ src dst Q hQ] at h₃
    rw [← Finset.sum_mul] at h₃
    exact (mul_le_mul_iff_of_pos_right hZ).mp h₃
  have hClear (y : V) : q≤orderedFKWeightedEvent W (fun a => orderedMeshClearColumn a y) := by
    have h := orderedFKMeshClearColumn_trial M s d J g hJ hg y (fun _ => True)
      (fun _ _ _ _ => Iff.rfl)
    simp only [true_and] at h
    have hmass : orderedFKEventMass src dst Q (fun _ => True)=Z := by
      simp [Z,orderedFKEventMass,fkFreePartition]
    change q*orderedFKEventMass src dst Q (fun _ => True)≤
      orderedFKEventMass src dst Q (fun a => orderedMeshClearColumn a y) at h
    rw [hmass,orderedFKEventMass_eq_weighted_mulZ src dst Q hQ] at h
    exact (mul_le_mul_iff_of_pos_right hZ).mp h
  have hLower (z : V×V) :
      q*orderedFKWeightedEvent W (P z)≤orderedAnnulusMeshSeamRate s d J g z.1 z.2 M := by
    have hP0 : 0≤orderedFKWeightedEvent W (P z) := by
      unfold orderedFKWeightedEvent
      exact div_nonneg (Finset.sum_nonneg (fun w _ => by split <;> simp [hW w])) hZ.le
    have hA := orderedFKWeightedEvent_increasing_assoc W hW hZ
      (fkFreeBondMarginal_logsupermodular src dst Q hQ)
      (fun a => orderedMeshClearColumn a z.2) (P z)
      (fun _ _ hh => orderedAnnulusTargetClear_mono z.2 hh)
      (fun _ _ hh => orderedAnnulusTargetTime_mono s d z.1 z.2 hh)
    refine (mul_le_mul_of_nonneg_right (hClear z.2) hP0).trans (hA.trans ?_)
    apply orderedFKWeightedEvent_mono W hW
    rintro w ⟨hC,t,hT⟩
    exact Relation.EqvGen.trans _ _ _ hT
      (Relation.EqvGen.symm _ _ (orderedMeshClearColumn_seam s d w z.2 hC t))
  by_contra hNone
  have hNone' (z : V×V) (hz : z∈I) : orderedAnnulusMeshSeamRate s d J g z.1 z.2 M<q*r := by
    have hz' := (Finset.mem_filter.mp hz).2
    apply lt_of_not_ge
    intro hh
    apply hNone
    refine ⟨z.1,z.2,hz'.1,hz'.2,?_⟩
    change q/(4*C) ≤ _
    rwa [show q/(4*C)=q*r by unfold r; ring]
  have hSmall (z : V×V) (hz : z∈I) : orderedFKWeightedEvent W (P z)≤r :=
    (mul_le_mul_iff_of_pos_left hq).mp ((hLower z).trans (hNone' z hz).le)
  have hCard : (I.card:ℝ)≤C := by
    unfold C
    exact_mod_cast Finset.card_le_univ I
  have hh : ∑ z∈I,orderedFKWeightedEvent W (P z)≤1/4 := by
    calc
      _ ≤ ∑ _∈I,r := Finset.sum_le_sum hSmall
      _ = (I.card:ℝ)*r := by simp
      _ ≤ C*r := mul_le_mul_of_nonneg_right hCard hr
      _ = _ := by unfold r; field_simp
  linarith only [hHZ,hUnion,hh]

end FixedMesh

section Limit
variable {V E : Type*} [Fintype V] [Fintype E] [Nonempty V]
variable [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)]

theorem orderedAnnulusFace_to_plainSeam (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g) (A B : V → Prop)
    (hFace : orderedCircleFaceArmFailure s d J hJ g hg.le A B<1/2) :
    ∃ x y : V, A x ∧ B y ∧
      Real.exp (-2*g)/(8*(Fintype.card (V×V):ℝ))<orderedAnnulusPlainSeamRate s d J g hJ hg.le x y := by
  let I : Finset (V×V) := Finset.univ.filter (fun z => A z.1 ∧ B z.2)
  let p : ℝ := Real.exp (-2*g)/(4*(Fintype.card (V×V):ℝ))
  have hp : 0<p := by unfold p; exact div_pos (Real.exp_pos _) (mul_pos (by norm_num)
    (by exact_mod_cast Fintype.card_pos))
  have hHalf : Real.exp (-2*g)/(8*(Fintype.card (V×V):ℝ))=p/2 := by
    unfold p
    ring
  rw [hHalf]
  by_contra hNone
  have hM : ∀ᶠ M : ℕ in atTop, orderedMeshFaceArmFailure s d J g A B M≤1/2 :=
    ((tendsto_order.mp (orderedMeshFaceArmFailure_tendsto s d J hJ g hg A B)).2 _ hFace).mono
      (fun _ hh => hh.le)
  have hCache : ∀ᶠ M : ℕ in atTop, ∀ z∈I, orderedAnnulusMeshSeamRate s d J g z.1 z.2 M<p := by
    apply I.eventually_all.mpr
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    have hL : orderedAnnulusPlainSeamRate s d J g hJ hg.le z.1 z.2≤p/2 :=
      le_of_not_gt (fun hh => hNone ⟨z.1,z.2,hz'.1,hz'.2,hh⟩)
    exact (tendsto_order.mp (orderedAnnulusMeshSeamRate_tendsto s d J hJ g hg z.1 z.2)).2 p
      (hL.trans_lt (by linarith only [hp]))
  have hBad : ∀ᶠ M : ℕ in atTop, False := by
    filter_upwards [hM,hCache] with M hM' hCache'
    obtain ⟨x,y,hA,hB,hxy⟩ := orderedAnnulusFace_to_meshSeam M s d J hJ g hg A B hM'
    exact (not_lt_of_ge hxy) (hCache' (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA,hB⟩))
  exact hBad.exists.choose_spec

end Limit
end TFIMCKG
