module
public import TFIMCKG.OrderedBandWitness
public import TFIMCKG.DisorderedLPPLMetricBridge

/-! Literal inset measured square of whole B-by-B blocks, and low
and high horizontal (or vertical) bands. No small ball can touch
both bands, even if the ambient boundary is periodic. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

abbrev OrderedMeasuredBoard (q : ℕ) := Fin q × Fin q

def orderedPhysicalAxis {n : ℕ} (axis : Bool) (x : Fin n × Fin n) : Fin n :=
  if axis then x.1 else x.2

def orderedMeasuredBlock (L B q o : ℕ) (k : OrderedMeasuredBoard q) : Finset (Site L) :=
  Finset.univ.filter fun x =>
    o+B*k.1.val≤x.1.val ∧ x.1.val<o+B*(k.1.val+1) ∧
      o+B*k.2.val≤x.2.val ∧ x.2.val<o+B*(k.2.val+1)

theorem orderedMeasuredBlock_axis {L B q o : ℕ} (k : OrderedMeasuredBoard q)
    (x : Site L) (axis : Bool) (hx : x∈orderedMeasuredBlock L B q o k) :
    o+B*(orderedPhysicalAxis axis k).val≤(orderedPhysicalAxis axis x).val ∧
      (orderedPhysicalAxis axis x).val<o+B*((orderedPhysicalAxis axis k).val+1) := by
  have h := (Finset.mem_filter.mp hx).2
  cases axis
  · exact h.2.2
  · exact ⟨h.1,h.2.1⟩

def orderedPhysicalBand {q : ℕ} (paths : Set (Set (OrderedMeasuredBoard q)))
    (axis : Bool) (lo hi : ℕ) (b : Bool) : Set (Set (OrderedMeasuredBoard q)) :=
  {P | P∈paths ∧ ∀ k∈P, if b then hi≤(orderedPhysicalAxis axis k).val
    else (orderedPhysicalAxis axis k).val<lo}

theorem orderedPhysicalAxis_distance_ball_pair {L : ℕ} (b : Boundary) (i x y : Site L)
    (R : ℕ) (hx : x∈spinLightConeBall b i R) (hy : y∈spinLightConeBall b i R)
    (axis : Bool) :
    disorderedCoordinateDistance b (orderedPhysicalAxis axis x) (orderedPhysicalAxis axis y)<2*R := by
  have hx' : disorderedLatticeDistance b i x<R := by
    rw [disorderedLatticeDistance_eq_graph]
    exact (mem_spinLightConeBall_iff_dist b i x R).mp hx
  have hy' : disorderedLatticeDistance b i y<R := by
    rw [disorderedLatticeDistance_eq_graph]
    exact (mem_spinLightConeBall_iff_dist b i y R).mp hy
  rw [disorderedLatticeDistance_comm] at hx'
  have hd := (disorderedLatticeDistance_triangle b x i y).trans_lt (by omega :
    disorderedLatticeDistance b x i+disorderedLatticeDistance b i y<2*R)
  have hAxis : disorderedCoordinateDistance b (orderedPhysicalAxis axis x) (orderedPhysicalAxis axis y)≤
      disorderedLatticeDistance b x y := by
    cases axis <;> unfold orderedPhysicalAxis disorderedLatticeDistance <;> simp <;> omega
  exact hAxis.trans_lt hd

theorem orderedPhysicalBand_one_missed (L B q o lo hi R : ℕ) (b : Boundary) (i : Site L)
    (axis : Bool) (paths : Set (Set (OrderedMeasuredBoard q)))
    (hGap : B*lo+2*R≤B*hi) (hWrap : B*q+2*R≤L) :
    ∃ j : Bool, ∀ P∈orderedPhysicalBand paths axis lo hi j,
      Disjoint P (orderedTouchedBlocks (orderedMeasuredBlock L B q o) (spinLightConeBall b i R)) := by
  by_contra h
  push Not at h
  obtain ⟨P,hP,hDP⟩ := h false
  obtain ⟨Q,hQ,hDQ⟩ := h true
  obtain ⟨u,hu,huT⟩ := Set.not_disjoint_iff.mp hDP
  obtain ⟨v,hv,hvT⟩ := Set.not_disjoint_iff.mp hDQ
  obtain ⟨x,hx,hxR⟩ := huT
  obtain ⟨y,hy,hyR⟩ := hvT
  have huL : (orderedPhysicalAxis axis u).val<lo := hP.2 u hu
  have hvH : hi≤(orderedPhysicalAxis axis v).val := hQ.2 v hv
  have hxL := orderedMeasuredBlock_axis u x axis hx
  have hyH := orderedMeasuredBlock_axis v y axis hy
  let x' := (orderedPhysicalAxis axis x).val
  let y' := (orderedPhysicalAxis axis y).val
  have hx₀ : o≤x' := by omega
  have hy₀ : y'<o+B*q :=
    hyH.2.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ (orderedPhysicalAxis axis v).isLt) _)
  have hx₁ : x'<o+B*lo :=
    hxL.2.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ huL) _)
  have hy₁ : o+B*hi≤y' :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hvH) _).trans hyH.1
  have hOrd : x'≤y' := by omega
  have hδLo : 2*R≤Nat.dist x' y' := by
    unfold Nat.dist
    omega
  have hδHi : Nat.dist x' y'≤B*q := by
    unfold Nat.dist
    omega
  have hMetric := orderedPhysicalAxis_distance_ball_pair b i x y R hxR hyR axis
  have hClose : disorderedCoordinateDistance b (orderedPhysicalAxis axis x) (orderedPhysicalAxis axis y)≥2*R := by
    cases b
    · exact hδLo
    · change 2*R≤min (Nat.dist x' y') (L-Nat.dist x' y')
      exact le_min hδLo (by omega)
  exact (not_lt_of_ge hClose) hMetric

end TFIMCKG
