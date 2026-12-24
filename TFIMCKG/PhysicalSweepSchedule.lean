module
public import TFIMCKG.PhysicalChebyshevSignal

/-! An explicit existence theorem for an admissible full physical schedule:
842 layers, no omissions or repetitions, exactly one gate per cell. -/
@[expose] public noncomputable section
namespace TFIMCKG
theorem exists_physical_sweep_schedule {L r : ℕ} (b : Boundary) (hr : 0<r) (hL : r≤L) :
    ∃ c : List (List (SpinCellLabel L r)), c.length=29^2+1 ∧
      c.flatten.length=(L/r)^2 ∧ c.flatten.Nodup ∧ (∀u, u∈c.flatten) ∧
      ∀l∈c, l.Pairwise (fun u v => ¬paddedCellTouch b hr hL u v) := by
  classical
  obtain ⟨col,hcol⟩ := spinCellPadded_coloring b hr hL
  let A := (Finset.univ : Finset (Fin (29^2+1))).toList
  let f := fun j : Fin (29^2+1) => (Finset.univ.filter fun u : SpinCellLabel L r => col u=j).toList
  let c := A.map f
  have hf (i u) : u∈f i ↔ col u=i := by simp [f]
  have hfnd (i) : (f i).Nodup := Finset.nodup_toList _
  have hA (i : Fin (29^2+1)) : i∈A := by simp [A]
  have hn : c.flatten.Nodup := by
    apply List.nodup_flatten.mpr
    constructor
    · intro l hl; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl; exact hfnd j
    · change List.Pairwise List.Disjoint (A.map f)
      rw [List.pairwise_map]
      apply (Finset.nodup_toList _).imp
      intro i j hij u hu hu'
      exact hij ((hf i u).mp hu ▸ (hf j u).mp hu')
  have hall (u) : u∈c.flatten := List.mem_flatten.mpr ⟨f (col u),List.mem_map.mpr ⟨_,hA _,rfl⟩,(hf ..).mpr rfl⟩
  have hc : c.flatten.toFinset = Finset.univ := by ext u;simp [hall]
  refine ⟨c,by simp [c,A],?_,hn,hall,?_⟩
  · rw [←List.toFinset_card_of_nodup hn,hc];simp [SpinCellLabel,pow_two]
  · intro l h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    apply (hfnd j).pairwise_of_forall_ne
    intro u hu v hv huv
    rintro (e|e)
    · exact huv e
    · exact e (hcol u v huv (((hf _ _).mp hu).trans ((hf _ _).mp hv).symm))
end TFIMCKG
