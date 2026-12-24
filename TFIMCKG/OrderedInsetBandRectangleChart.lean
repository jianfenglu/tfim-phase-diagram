module
public import TFIMCKG.OrderedInsetBandPathRestriction
public import TFIMCKG.OrderedRectSquarePhysicalBonds

/-! Exact rectangle chart in each of the four measured bands.
Natural coordinates outside the rectangle are irrelevant; on the
fitted domain they are literal coordinates, not wraps. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedInsetBandOffset (w : ℕ) (j : Bool) : ℕ := if j then 3*w else 0

def orderedInsetBandChart (w : ℕ) (hw : 0<w) (axis j : Bool) (x y : ℕ) :
    OrderedMeasuredBoard (4*w) :=
  let u : Fin (4*w) := ⟨x%(4*w),Nat.mod_lt _ (by omega)⟩
  let v : Fin (4*w) := ⟨(orderedInsetBandOffset w j+y)%(4*w),Nat.mod_lt _ (by omega)⟩
  if axis then (v,u) else (u,v)

theorem orderedInsetBandChart_coordinates (w : ℕ) (hw : 0<w) (axis j : Bool) (x y : ℕ)
    (hx : x≤4*w-1) (hy : y≤w-1) :
    (orderedPhysicalAxis (!axis) (orderedInsetBandChart w hw axis j x y)).val=x ∧
    (orderedPhysicalAxis axis (orderedInsetBandChart w hw axis j x y)).val=orderedInsetBandOffset w j+y := by
  have hX : x<4*w := by omega
  have hY : orderedInsetBandOffset w j+y<4*w := by
    cases j <;> simp [orderedInsetBandOffset] <;> omega
  cases axis <;> simp [orderedPhysicalAxis,orderedInsetBandChart,Nat.mod_eq_of_lt hX,Nat.mod_eq_of_lt hY]

theorem orderedInsetBandChart_injective (w : ℕ) (hw : 0<w) (axis j : Bool) :
    Set.InjOn (fun p : ℕ×ℕ =>orderedInsetBandChart w hw axis j p.1 p.2)
      (orderedPrimalRectSites (4*w-1) (w-1)) := by
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu h
  have h₁ := orderedInsetBandChart_coordinates w hw axis j x y hx.1 hx.2
  have h₂ := orderedInsetBandChart_coordinates w hw axis j u v hu.1 hu.2
  change orderedInsetBandChart w hw axis j x y=orderedInsetBandChart w hw axis j u v at h
  rw [h] at h₁
  apply Prod.ext
  · exact h₁.1.symm.trans h₂.1
  · have h := h₁.2.symm.trans h₂.2
    omega

theorem orderedInsetBandChart_fits (w : ℕ) (hw : 0<w) (axis j : Bool) (x y : ℕ)
    (hx : x≤4*w-1) (hy : y≤w-1) :
    orderedInsetBandPred axis w (3*w) j (orderedInsetBandChart w hw axis j x y) := by
  have hc := (orderedInsetBandChart_coordinates w hw axis j x y hx hy).2
  unfold orderedInsetBandPred
  rw [hc]
  cases j <;> simp [orderedInsetBandOffset] <;> omega

theorem orderedInsetBandChart_adjacent (w : ℕ) (hw : 0<w) (axis j : Bool)
    (a b : ℕ×ℕ) (ha : a∈orderedPrimalRectSites (4*w-1) (w-1))
    (hb : b∈orderedPrimalRectSites (4*w-1) (w-1))
    (hab : (a.1+1=b.1∧a.2=b.2)∨(a.1=b.1∧a.2+1=b.2)) :
    (orderedBandInducedGraph (tfimCutGraph (4*w) .free) (orderedInsetBandPred axis w (3*w) j)).Adj
      (orderedInsetBandChart w hw axis j a.1 a.2) (orderedInsetBandChart w hw axis j b.1 b.2) := by
  let x := orderedInsetBandChart w hw axis j a.1 a.2
  let y := orderedInsetBandChart w hw axis j b.1 b.2
  refine ⟨?_,orderedInsetBandChart_fits w hw axis j a.1 a.2 ha.1 ha.2,
    orderedInsetBandChart_fits w hw axis j b.1 b.2 hb.1 hb.2⟩
  have hx := orderedInsetBandChart_coordinates w hw axis j a.1 a.2 ha.1 ha.2
  have hy := orderedInsetBandChart_coordinates w hw axis j b.1 b.2 hb.1 hb.2
  change adjacent .free x y=true
  have hh : (x.2=y.2 ∧ x.1.val+1=y.1.val)∨(x.1=y.1 ∧ x.2.val+1=y.2.val) := by
    change (orderedPhysicalAxis (!axis) x).val=a.1 ∧
      (orderedPhysicalAxis axis x).val=orderedInsetBandOffset w j+a.2 at hx
    change (orderedPhysicalAxis (!axis) y).val=b.1 ∧
      (orderedPhysicalAxis axis y).val=orderedInsetBandOffset w j+b.2 at hy
    obtain ⟨hx₁,hx₂⟩ := hx
    obtain ⟨hy₁,hy₂⟩ := hy
    cases axis <;> simp [orderedPhysicalAxis] at hx₁ hx₂ hy₁ hy₂
    · rcases hab with ⟨h,h'⟩|⟨h,h'⟩
      · exact Or.inl ⟨Fin.ext (by omega),by omega⟩
      · exact Or.inr ⟨Fin.ext (by omega),by omega⟩
    · rcases hab with ⟨h,h'⟩|⟨h,h'⟩
      · exact Or.inr ⟨Fin.ext (by omega),by omega⟩
      · exact Or.inl ⟨Fin.ext (by omega),by omega⟩
  have hn : x≠y := by
    intro he
    have hx := congrArg (fun z : OrderedMeasuredBoard (4*w)=>z.1.val) he
    have hy := congrArg (fun z : OrderedMeasuredBoard (4*w)=>z.2.val) he
    rcases hh with ⟨_,h⟩|⟨_,h⟩ <;> omega
  simp only [adjacent,coordinateNeighbor,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨hn,?_⟩
  rcases hh with ⟨h,h'⟩|⟨h,h'⟩
  · exact Or.inr ⟨h,Or.inl h'⟩
  · exact Or.inl ⟨h,Or.inl h'⟩

end TFIMCKG
