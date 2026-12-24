module

public import TFIMCKG.NewResults.Slab.Fields
public import TFIMCKG.NewResults.Slab.Write

/-!
# Hard pins and the support of the mesh law

All sites on the two time faces, all exterior sites, and all previously
pinned interior rods are fixed. Once a legal sample exists, its values on
this set characterize the support, with no multiplicity from seams.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {L m N n : ℕ} {S B : Finset (Site L)} {P : Finset ↥S}
  {z : MeshQuery S B m N} {x x₀ : MeshInterior S m N}

def slabFixed (P : Finset ↥S) (n : ℕ) : Finset (FKTrotterVertex L n) :=
  Finset.univ.filter fun a => a.2 = 0 ∨ a.2 = Fin.last n ∨
    ∀ hi : a.1 ∈ S, (⟨a.1,hi⟩ : ↥S) ∈ P

@[simp] theorem mem_slabFixed {i : Site L} {k : Fin (n+1)} :
    (i,k) ∈ slabFixed P n ↔ k = 0 ∨ k = Fin.last n ∨
      ∀ hi : i ∈ S, (⟨i,hi⟩ : ↥S) ∈ P := by
  simp only [slabFixed, Finset.mem_filter, Finset.mem_univ, true_and]

theorem slabRead_slabWrite (hm : 0 < m) (hN : 0 < N) (hx : SlabLegal P z x) :
    slabRead S m N (slabWrite z x) = x := by
  funext i
  unfold slabRead
  simp only [slabWrite_inside]
  exact slabRod_slabUnroll hm hN (hx.2 i)

theorem slabWrite_faces (hm : 0 < m) (hN : 0 < N) (hx : SlabLegal P z x) (i : ↥S) :
    slabWrite z x (i.val,0) = z.1.1 i.val ∧
    slabWrite z x (i.val,Fin.last (m*N)) = z.1.2 i.val := by
  apply (rodAdmissible_slabRod_iff hm hN _ _ (fun k => slabWrite z x (i.val,k))).mp
  change rodAdmissible _ _ (slabRead S m N (slabWrite z x) i)
  rw [slabRead_slabWrite hm hN hx]
  exact hx.2 i

theorem slabWrite_fixed (hm : 0 < m) (hN : 0 < N) (hx₀ : SlabLegal P z x₀)
    (hx : SlabLegal P z x) :
    ∀ a ∈ slabFixed P (m*N), slabWrite z x a = slabWrite z x₀ a := by
  rintro ⟨i,k⟩ ha
  by_cases hi : i ∈ S
  · let j : ↥S := ⟨i,hi⟩
    rcases mem_slabFixed.mp ha with rfl | rfl | h
    · exact (slabWrite_faces hm hN hx j).1.trans (slabWrite_faces hm hN hx₀ j).1.symm
    · exact (slabWrite_faces hm hN hx j).2.trans (slabWrite_faces hm hN hx₀ j).2.symm
    · rw [slabWrite_inside z x j, slabWrite_inside z x₀ j,
        hx.1 j (h hi), hx₀.1 j (h hi)]
  · exact slabWrite_outside z x x₀ hi k

variable {s : SpinConfig (FKTrotterVertex L (m*N))}

theorem slabRead_legal (hm : 0 < m) (hN : 0 < N) (hx₀ : SlabLegal P z x₀)
    (hs : ∀ a ∈ slabFixed P (m*N), s a = slabWrite z x₀ a) :
    SlabLegal P z (slabRead S m N s) := by
  constructor
  · intro i hi
    have he : (fun k => s (i.val,k)) = (fun k => slabWrite z x₀ (i.val,k)) :=
      funext fun k => hs _ (mem_slabFixed.mpr (.inr (.inr (fun _ => hi))))
    rw [← hx₀.1 i hi, ← congrFun (slabRead_slabWrite hm hN hx₀) i]
    exact congrArg (slabRod m N) he
  · intro i
    apply (rodAdmissible_slabRod_iff hm hN _ _ (fun k => s (i.val,k))).mpr
    obtain ⟨h₁,h₂⟩ := slabWrite_faces hm hN hx₀ i
    exact ⟨(hs _ (mem_slabFixed.mpr (.inl rfl))).trans h₁,
      (hs _ (mem_slabFixed.mpr (.inr (.inl rfl)))).trans h₂⟩

theorem slabWrite_slabRead (hm : 0 < m) (hN : 0 < N) (hx₀ : SlabLegal P z x₀)
    (hs : ∀ a ∈ slabFixed P (m*N), s a = slabWrite z x₀ a) :
    slabWrite z (slabRead S m N s) = s := by
  funext ⟨i,k⟩
  by_cases hi : i ∈ S
  · let j : ↥S := ⟨i,hi⟩
    have he : s (i,0) = z.1.1 i :=
      (hs _ (mem_slabFixed.mpr (.inl rfl))).trans (slabWrite_faces hm hN hx₀ j).1
    rw [slabWrite_inside z _ j, show z.1.1 j.val = s (i,0) from he.symm]
    exact congrFun (slabUnroll_slabRod m N (fun t => s (i,t))) k
  · exact (slabWrite_outside z _ x₀ hi k).trans
      (hs _ (mem_slabFixed.mpr (.inr (.inr (fun h => (hi h).elim))))).symm

theorem exists_slabLegal {b : Boundary} {K g h : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hp : 0 < queryMass (meshQueryWeight b K g h S B) P z) :
    ∃ x, SlabLegal P z x := by
  rw [← sum_meshPinnedWeight] at hp
  obtain ⟨x,-,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  exact ⟨x,(meshPinnedWeight_pos_iff b K hg hh P z x).mp
    (lt_of_le_of_ne (meshPinnedWeight_nonneg b K g h hg hh P z x) (Ne.symm hx))⟩

end TFIMCKG
