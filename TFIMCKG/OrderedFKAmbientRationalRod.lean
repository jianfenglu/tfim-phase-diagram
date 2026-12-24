module
public import TFIMCKG.OrderedFKAmbientConnectionGeometry
public import TFIMCKG.OrderedFKWindowDecodedSample
public import TFIMCKG.OrderedInfiniteFKRationalAddresses

/-! Each real-time point communicates with a rational point on its
own rod. At a death at the query time we approach from the left and
stop before using the death cell's outgoing edge. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical Topology

theorem orderedFKDyadicHalfOpenCell_mono_on (n : ℕ) {s t : ℝ}
    (hs : s∈Set.Ico (0:ℝ) 1) (ht : t∈Set.Ico (0:ℝ) 1) (hst : s≤t) :
    halfOpenCircleCell (orderedFKDyadicMeshSize n) s≤
      halfOpenCircleCell (orderedFKDyadicMeshSize n) t := by
  let i := halfOpenCircleCell (orderedFKDyadicMeshSize n) s
  let j := halfOpenCircleCell (orderedFKDyadicMeshSize n) t
  have hi := (orderedFKDyadicHalfOpenCell_iff n hs i).mp rfl
  have hj := (orderedFKDyadicHalfOpenCell_iff n ht j).mp rfl
  change i≤j
  by_contra h
  have hcast : (j.val:ℝ)+1≤(i.val:ℝ) := by
    have hn : j.val+1 ≤ i.val := Nat.succ_le_of_lt (lt_of_not_ge h)
    exact_mod_cast hn
  have hh := div_le_div_of_nonneg_right hcast (show 0≤(2:ℝ)^n by positivity)
  exact (not_lt_of_ge (le_refl ((i.val:ℝ)/(2:ℝ)^n)))
    (((hi.1.trans hst).trans_lt hj.2).trans_le hh)

theorem orderedFKAmbientDyadicConnected_sameRod (R n : ℕ)
    (C : OrderedFKAmbientDyadicCode) (x : Site (2*R+1))
    (i j : Fin (orderedFKDyadicMeshSize n+1)) (hij : i≤j)
    (h : ∀ k : Fin (orderedFKDyadicMeshSize n+1),i≤k → k<j →
      C (orderedFKCenteredTag R (.inr x),n,k.val)=true) :
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag R) C) n)
      (x,i) (x,j) := by
  let M := orderedFKDyadicMeshSize n
  let P (b : ℕ) := ∀ hb : b<M+1, b≤j.val →
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag R) C) n)
      (x,i) (x,⟨b,hb⟩)
  have hP (b : ℕ) (hb : i.val≤b) : P b := by
    induction b, hb using Nat.le_induction with
    | base =>
      intro hb _
      exact Relation.EqvGen.refl _
    | succ b hb ih =>
      intro hB hJ
      let k : Fin (M+1) := ⟨b,by omega⟩
      have hk : k<j := by change b<j.val; omega
      have hk' : k<Fin.last M := lt_of_lt_of_le hk (Fin.le_last j)
      have he : k+1 = (⟨b+1,hB⟩ : Fin (M+1)) :=
        Fin.ext (Fin.val_add_one_of_lt hk')
      have hstep : fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
          (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag R) C) n)
          (x,k) (x,k+1) :=
        Relation.EqvGen.rel _ _ ⟨.inr (x,k),h k hb hk,rfl,rfl⟩
      rw [←he]
      exact Relation.EqvGen.trans _ _ _ (ih k.isLt (by omega)) hstep
  exact hP j.val hij j.isLt le_rfl

theorem orderedFKAmbientSameSiteRational_of_simpleDecoded
    (C : OrderedFKAmbientDyadicCode) (hC : OrderedFKAmbientSimpleDecoded C) :
    OrderedFKSameSiteRational orderedFKAmbientInsideConnection C := by
  intro p
  by_cases h0 : p.2.val=0
  · refine ⟨orderedWorldlineZeroRational,?_⟩
    have hp : orderedRationalFKPoint_real (p.1,orderedWorldlineZeroRational)=p := by
      apply Prod.ext
      · rfl
      apply Subtype.ext
      simpa [orderedRationalFKPoint_real,orderedWorldlineZeroRational] using h0.symm
    rw [hp]
    exact (orderedFKAmbientReached_equivalence C).refl p
  obtain ⟨R,x,hx⟩ := (orderedFKAmbientPoint_eventually_fits p).exists
  let a := orderedFKCenteredTag R (.inr x)
  let D := (hC.finite a).toFinset
  let B := insert (0:ℝ) (D.filter fun u=>u<p.2.val)
  let hB : B.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let b := B.max' hB
  have hb : b∈B := Finset.max'_mem _ _
  have hb0 : 0≤b := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hbt : b<p.2.val := by
    rcases Finset.mem_insert.mp hb with he|h
    · rw [he]
      exact lt_of_le_of_ne p.2.property.1 (Ne.symm h0)
    · exact (Finset.mem_filter.mp h).2
  obtain ⟨q,hbq,hqt⟩ := orderedWorldline_exists_rational_between p.2.property.2.le hb0 hbt
  let z := orderedRationalFKPoint_real (p.1,q)
  let Q := insert z.2.val (insert p.2.val D)
  have hQ (u : ℝ) (hu : u∈Q) : u∈Set.Ico (0:ℝ) 1 := by
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact z.2.property
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact p.2.property
    · exact orderedFKDecodedTime_mem_unit ((hC.finite a).mem_toFinset.mp hu)
  refine ⟨q,Set.mem_iUnion.mpr ⟨R,x,x,hx,hx,?_⟩⟩
  unfold orderedFKDyadicCodeEventuallyConnected
  filter_upwards [orderedFKWindowQueryCells_query_separated_eventually Q hQ] with n hN
  let i := halfOpenCircleCell (orderedFKDyadicMeshSize n) z.2.val
  let j := halfOpenCircleCell (orderedFKDyadicMeshSize n) p.2.val
  have hij : i≤j := orderedFKDyadicHalfOpenCell_mono_on n z.2.property p.2.property hqt.le
  apply Relation.EqvGen.symm _ _ _
  refine orderedFKAmbientDyadicConnected_sameRod R n C x i j hij (fun k hik hkj=>?_)
  have hk : k.val<2^n := by rw [←orderedFKDyadicMeshSize_succ]; exact k.isLt
  have hDeath : orderedFKAmbientIsDeath a=true := rfl
  have hVacant : ¬C∈orderedFKCodeOccupied orderedFKAmbientIsDeath a n k.val := by
    rw [hC.readout a n k.val hk]
    rintro ⟨t,ht,hcell⟩
    have htD : t∈D := (hC.finite a).mem_toFinset.mpr ht
    have htu := orderedFKDecodedTime_mem_unit ht
    have hcell' := (orderedFKDyadicHalfOpenCell_iff n htu k).mpr hcell
    by_cases hlt : t<p.2.val
    · have htb : t≤b := Finset.le_max' _ _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨htD,hlt⟩))
      have htq : t<z.2.val := htb.trans_lt hbq
      have htQ : t∈Q := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem htD)
      have hzQ : z.2.val∈Q := Finset.mem_insert_self _ _
      have hne : halfOpenCircleCell (orderedFKDyadicMeshSize n) t ≠ i :=
        fun he=>htq.ne (hN.1 htQ hzQ he)
      have hle := orderedFKDyadicHalfOpenCell_mono_on n htu z.2.property htq.le
      rw [hcell'] at hne hle
      exact hne (le_antisymm hle hik)
    · have hle := orderedFKDyadicHalfOpenCell_mono_on n p.2.property htu (le_of_not_gt hlt)
      rw [hcell'] at hle
      exact (not_lt_of_ge hle) hkj
  have hFalse : C (a,n,k.val)≠false := by
    intro he
    apply hVacant
    change C (a,n,k.val)= !(orderedFKAmbientIsDeath a)
    rw [hDeath]
    exact he
  cases hb' : C (a,n,k.val) <;> simp_all [a]

theorem orderedFKAmbientSameSiteRational_ae
    (μ : Measure OrderedFKAmbientDyadicCode)
    (h : ∀ᵐ C ∂μ,OrderedFKAmbientSimpleDecoded C) :
    ∀ᵐ C ∂μ,OrderedFKSameSiteRational orderedFKAmbientInsideConnection C :=
  h.mono orderedFKAmbientSameSiteRational_of_simpleDecoded

end TFIMCKG
