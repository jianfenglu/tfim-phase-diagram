module
public import TFIMCKG.FieldCutPlanarCracks
/-! An odd positive-ray crack forces a dual component to reach the negative
ray. Its proof only uses finite parity, not a Jordan-curve theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

def fieldDualSetoid (B : Finset FieldGridDualEdge) : Setoid FieldGridPoint :=
  fkClusterSetoid fieldDualSrc fieldDualDst (fun e => decide (e∈B))

def fieldDualComponent (B : Finset FieldGridDualEdge) (z : FieldGridPoint) : Quotient (fieldDualSetoid B) :=
  Quotient.mk _ z

theorem fieldDualComponent_edge {B : Finset FieldGridDualEdge} {e : FieldGridDualEdge} (h : e∈B) :
    fieldDualComponent B (fieldDualSrc e) = fieldDualComponent B (fieldDualDst e) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,decide_eq_true h,rfl,rfl⟩)

def fieldDualComponentEdges (B : Finset FieldGridDualEdge) (c : Quotient (fieldDualSetoid B)) :
    Finset FieldGridDualEdge :=
  B.filter (fun e => fieldDualComponent B (fieldDualSrc e)=c)

private theorem fieldDualPair_zero_of_not_end {e : FieldGridDualEdge} {z : FieldGridPoint}
    (h₁ : fieldDualSrc e ≠ z) (h₂ : fieldDualDst e ≠ z) :
    simonPair (fieldDualSrc e) (fieldDualDst e) z = 0 := by
  simp [simonPair,simonDelta,h₁,h₂]

theorem fieldDualComponent_even (P : Finset FieldGridPoint) (c : Quotient (fieldDualSetoid (fieldDualBoundary P)))
    (z : FieldGridPoint) :
    (∑ e ∈ fieldDualComponentEdges (fieldDualBoundary P) c,
      simonPair (fieldDualSrc e) (fieldDualDst e) z) = 0 := by
  let B := fieldDualBoundary P
  have hend (e : FieldGridDualEdge) (he : e∈B) :
      fieldDualSrc e=z ∨ fieldDualDst e=z → fieldDualComponent B (fieldDualSrc e)=fieldDualComponent B z := by
    rintro (h|h)
    · rw [h]
    · rw [←h]
      exact fieldDualComponent_edge he
  by_cases hz : fieldDualComponent B z=c
  · trans ∑ e ∈ B, simonPair (fieldDualSrc e) (fieldDualDst e) z
    · unfold fieldDualComponentEdges
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      by_cases hc : fieldDualComponent B (fieldDualSrc e)=c
      · exact ite_eq_left hc
      · rw [ite_eq_right hc]
        exact (fieldDualPair_zero_of_not_end
          (fun h => hc ((hend e he (Or.inl h)).trans hz))
          (fun h => hc ((hend e he (Or.inr h)).trans hz))).symm
    · exact fieldDualBoundary_even P z
  · apply Finset.sum_eq_zero
    intro e he
    obtain ⟨hb,hc⟩ := Finset.mem_filter.mp he
    refine fieldDualPair_zero_of_not_end ?_ ?_
    · intro h; exact hz ((hend e hb (Or.inl h)).symm.trans hc)
    · intro h; exact hz ((hend e hb (Or.inr h)).symm.trans hc)

private theorem fieldDual_sum_delta (A : Finset FieldGridPoint) (x : FieldGridPoint) :
    (∑ v ∈ A, simonDelta x v) = if x ∈ A then 1 else 0 := by
  by_cases hx : x∈A
  · rw [ite_eq_left hx,Finset.sum_eq_single_of_mem x hx]
    · simp [simonDelta]
    · intro v _ hv; simp [simonDelta,hv.symm]
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro v hv
    have hn : x ≠ v := by rintro rfl; exact hx hv
    simp [simonDelta,hn]

def fieldDualAxisEdge (x : ℤ) : FieldGridDualEdge := (true,(x,-1))

theorem fieldDualEven_axis_flux (B : Finset FieldGridDualEdge)
    (hEven : ∀ z, (∑ e ∈ B, simonPair (fieldDualSrc e) (fieldDualDst e) z) = 0) :
    (∑ e ∈ B.filter (fun e=> e.1=true ∧ e.2.2=(-1:ℤ)), (1:SimonBit)) = 0 := by
  let A₀ := B.biUnion (fun e => {fieldDualSrc e,fieldDualDst e})
  let A := A₀.filter (fun x => 0≤x.2)
  have hb (e : FieldGridDualEdge) (he : e∈B) :
      (∑ z ∈ A, simonPair (fieldDualSrc e) (fieldDualDst e) z) =
        if e.1=true ∧ e.2.2=(-1:ℤ) then 1 else 0 := by
    have hS : fieldDualSrc e∈A₀ := Finset.mem_biUnion.mpr ⟨e,he,by simp⟩
    have hD : fieldDualDst e∈A₀ := Finset.mem_biUnion.mpr ⟨e,he,by simp⟩
    simp only [simonPair,Pi.add_apply,Finset.sum_add_distrib,fieldDual_sum_delta,A,
      Finset.mem_filter,hS,hD,true_and]
    rcases e with ⟨b,x,y⟩
    by_cases h : y=(-1:ℤ)
    · subst y
      cases b <;> norm_num [fieldDualSrc,fieldDualDst]
    · by_cases hp : 0≤y
      · have hp' : 0≤y+1 := by omega
        cases b <;> simp [fieldDualSrc,fieldDualDst,h,hp,hp',simonBit_add_self]
      · have hp' : ¬0≤y+1 := by omega
        cases b <;> simp [fieldDualSrc,fieldDualDst,h,hp,hp']
  rw [Finset.sum_filter]
  calc
    _ = ∑ e ∈ B, ∑ z ∈ A, simonPair (fieldDualSrc e) (fieldDualDst e) z :=
      Finset.sum_congr rfl (fun e he => (hb e he).symm)
    _ = _ := by rw [Finset.sum_comm]; simp [hEven]

theorem fieldDualBoundary_opposite_rays {P : Finset FieldGridPoint}
    (h0 : ((0,0):FieldGridPoint)∈P) (N : ℕ)
    (hN : ∀ j : ℕ, N≤j → ((j:ℤ),0)∉P) :
    ∃ a b : ℤ, 0≤a ∧ b<0 ∧
      fieldDualAxisEdge a∈fieldDualBoundary P ∧ fieldDualAxisEdge b∈fieldDualBoundary P ∧
      fieldDualComponent (fieldDualBoundary P) (a,-1) =
        fieldDualComponent (fieldDualBoundary P) (b,-1) := by
  let B := fieldDualBoundary P
  let f (i : ℕ) := fieldDualAxisEdge (i:ℤ)
  let C (i : ℕ) := fieldDualComponent B (fieldDualSrc (f i))
  let R := (Finset.range N).filter (fun i => f i∈B)
  have hR : (∑ _i ∈ R, (1:SimonBit)) = 1 := by
    have hp := fieldDualBoundary_positive_ray h0 N (hN N le_rfl)
    calc
      _ = ∑ i ∈ Finset.range N, (if f i∈B then (1:SimonBit) else 0) := by unfold R; rw [Finset.sum_filter]
      _ = ∑ i ∈ Finset.range N, fieldGridCrack P (f i) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases simonBit_eq_zero_or_one (fieldGridCrack P (f i)) with h|h
        · have hni : f i∉B := fun hm => zero_ne_one (h.symm.trans ((fieldDualBoundary_mem P _).mp hm))
          simpa only [ite_eq_right hni] using h.symm
        · have hi : f i∈B := (fieldDualBoundary_mem P _).mpr h
          simpa only [ite_eq_left hi] using h.symm
      _ = 1 := hp
  have hPart : (∑ c ∈ R.image C, ∑ _i ∈ R.filter (fun i=> C i=c), (1:SimonBit)) = 1 :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi=>Finset.mem_image_of_mem C hi) (fun _ => (1:SimonBit))).trans hR
  obtain ⟨c,hc,hOdd⟩ : ∃ c∈R.image C, (∑ _i ∈ R.filter (fun i=> C i=c), (1:SimonBit))=1 := by
    by_contra! h
    have ha : (∑ c ∈ R.image C, ∑ _i ∈ R.filter (fun i=> C i=c), (1:SimonBit)) = 0 :=
      Finset.sum_eq_zero (fun c hc => (simonBit_eq_zero_or_one _).resolve_right (h c hc))
    exact zero_ne_one (ha.symm.trans hPart)
  obtain ⟨i,hi,hic⟩ := Finset.mem_image.mp hc
  have hia := (Finset.mem_filter.mp hi).2
  let D := fieldDualComponentEdges B c
  have hEven := fieldDualEven_axis_flux D (fieldDualComponent_even P c)
  obtain ⟨b,hb₀,hbD⟩ : ∃ b : ℤ, b<0 ∧ fieldDualAxisEdge b∈D := by
    by_contra! hn
    let F : ℕ ↪ FieldGridDualEdge := ⟨f,by
      intro i j h
      have he := congrArg (fun e : FieldGridDualEdge => e.2.1) h
      change (i:ℤ)=(j:ℤ) at he
      exact_mod_cast he⟩
    have he : D.filter (fun e=> e.1=true ∧ e.2.2=(-1:ℤ)) =
        (R.filter (fun i=> C i=c)).map F := by
      ext e
      constructor
      · intro hz
        obtain ⟨hd,hf,hh⟩ := Finset.mem_filter.mp hz
        have he : e=fieldDualAxisEdge e.2.1 := by
          rcases e with ⟨z,x,y⟩
          simp only at hf hh ⊢
          subst z y; rfl
        have hh₀ : 0≤e.2.1 := by
          by_contra! hx
          exact hn e.2.1 hx (he ▸ hd)
        let j := e.2.1.toNat
        have hj : (j:ℤ)=e.2.1 := Int.toNat_of_nonneg hh₀
        have hjf : f j=e := by rw [he]; unfold f; rw [hj]
        have hjb : f j∈B := hjf.symm ▸ (Finset.mem_filter.mp hd).1
        have hjN : j<N := by
          by_contra! hn'
          have hA := hN j hn'
          have hB := hN (j+1) (by omega)
          have h := fieldDualBoundary_primal_cut P (f j) hjb
          change (((j:ℤ),-1+1)∈P ∧ ((j:ℤ)+1,-1+1)∉P) ∨
            (((j:ℤ),-1+1)∉P ∧ ((j:ℤ)+1,-1+1)∈P) at h
          have hc : ((j:ℤ)+1) = ((j+1:ℕ):ℤ) := by norm_num
          simp only [show (-1:ℤ)+1=0 by decide,hc,hA,hB,false_and,and_false,or_self] at h
        refine Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN,hjb⟩,?_⟩,hjf⟩
        unfold C
        rw [hjf]
        exact (Finset.mem_filter.mp hd).2
      · intro he
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp he
        obtain ⟨hjR,hjC⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjR).2,hjC⟩,rfl,rfl⟩
    rw [he,Finset.sum_map,hOdd] at hEven
    exact one_ne_zero hEven
  obtain ⟨hbB,hbc⟩ := Finset.mem_filter.mp hbD
  exact ⟨(i:ℤ),b,Int.natCast_nonneg i,hb₀,hia,hbB,hic.trans hbc.symm⟩

end TFIMCKG
