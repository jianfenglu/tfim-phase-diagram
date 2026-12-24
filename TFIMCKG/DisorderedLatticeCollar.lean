module
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic
/-! Exact square-lattice collar cardinality in the Manhattan metric.
The four oriented half-open sides count each axis point exactly once. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def disorderedDiamondSide (r : ℕ) (i : Fin 4 × Fin r) : ℤ×ℤ :=
  let k : ℤ := i.2.val
  if i.1=0 then ((r:ℤ)-k,k)
  else if i.1=1 then (-k,(r:ℤ)-k)
  else if i.1=2 then (-((r:ℤ)-k),-k)
  else (k,-((r:ℤ)-k))

theorem disorderedDiamondSide_surj_shell (r : ℕ) (hr : 0<r) (v : ℤ×ℤ)
    (hv : v.1.natAbs+v.2.natAbs=r) :
    ∃ i : Fin 4 × Fin r, disorderedDiamondSide r i=v := by
  rcases v with ⟨x,y⟩
  change x.natAbs+y.natAbs=r at hv
  have hv' : (x.natAbs:ℤ)+(y.natAbs:ℤ)=(r:ℤ) := by exact_mod_cast hv
  by_cases hx : 0 < x
  · by_cases hy : 0 ≤ y
    · refine ⟨(0,⟨y.natAbs,by omega⟩),?_⟩
      simp [disorderedDiamondSide,Int.natAbs_of_nonneg hy]; omega
    · have hk : 0≤x := hx.le
      refine ⟨(3,⟨x.natAbs,by omega⟩),?_⟩
      simp [disorderedDiamondSide,Int.natAbs_of_nonneg hk]; omega
  · by_cases hy : 0 < y
    · refine ⟨(1,⟨x.natAbs,by omega⟩),?_⟩
      simp [disorderedDiamondSide,Int.ofNat_natAbs_of_nonpos (Int.le_of_not_gt hx)] <;> omega
    · by_cases hxn : x<0
      · refine ⟨(2,⟨y.natAbs,by omega⟩),?_⟩
        simp [disorderedDiamondSide,Int.ofNat_natAbs_of_nonpos (Int.le_of_not_gt hx),
        Int.ofNat_natAbs_of_nonpos (Int.le_of_not_gt hy)] <;> omega
      · have hx0 : x=0 := by omega
        refine ⟨(3,⟨0,hr⟩),?_⟩
        simp [disorderedDiamondSide,hx0]; omega

theorem disorderedLatticeCollar_card_le (r : ℕ) (hr : 0<r) (S : Finset (ℤ×ℤ))
    (hS : ∀ p∈S,p.1.natAbs+p.2.natAbs=r) :
    S.card ≤ 4*r := by
  calc
    S.card ≤ (Finset.univ.image (disorderedDiamondSide r)).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨i,hi⟩ := disorderedDiamondSide_surj_shell r hr p (hS p hp)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi⟩
    _ ≤ (Finset.univ : Finset (Fin 4 × Fin r)).card := Finset.card_image_le
    _ = _ := by simp

theorem disorderedEmbeddedCollar_card_le {V : Type*} (L : ℕ)
    (S : Finset V) (coord : V↪ℤ×ℤ) (hS : ∀ p∈S,(coord p).1.natAbs+(coord p).2.natAbs=L+1) :
    S.card ≤ 4*(L+1) := by
  classical
  rw [← Finset.card_map coord]
  apply disorderedLatticeCollar_card_le _ (Nat.succ_pos _)
  intro p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
  exact hS q hq

end TFIMCKG
