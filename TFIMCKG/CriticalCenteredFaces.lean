module
public import TFIMCKG.CriticalFaceBudget

/-! Literal inner/outer neighboring coordinates of the centered free shell. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def criticalCenteredEmbedding {r R : ℕ} (h : r < R) :
    Site (2*r+1) ↪ Site (2*R+1) where
  toFun x :=
    (⟨R-r+x.1.val, by have := x.1.isLt; omega⟩,
     ⟨R-r+x.2.val, by have := x.2.isLt; omega⟩)
  inj' := by
    intro x y he
    apply Prod.ext <;> apply Fin.ext
    · have he₁ := congrArg (fun z : Site (2*R+1) => z.1.val) he
      change R-r+x.1.val = R-r+y.1.val at he₁
      omega
    · have he₂ := congrArg (fun z : Site (2*R+1) => z.2.val) he
      change R-r+x.2.val = R-r+y.2.val at he₂
      omega

def criticalSquareBoxComplement {r R : ℕ} (h : r < R) :=
  {z : Site (2*R+1) // ¬∃ x, criticalCenteredEmbedding h x = z}

def criticalExitOuter {r R : ℕ} (h : r < R) (e : CriticalSquareExit r) : Site (2*R+1) :=
  let z : Fin (2*R+1) := ⟨R-r+e.2.val, by have := e.2.isLt; omega⟩
  let ell : Fin (2*R+1) := ⟨R-r-1, by omega⟩
  let rr : Fin (2*R+1) := ⟨R-r+2*r+1, by omega⟩
  if e.1.val = 0 then (ell,z)
  else if e.1.val = 1 then (rr,z)
  else if e.1.val = 2 then (z,ell)
  else (z,rr)

theorem criticalExitOuter_outside {r R : ℕ} (h : r < R) (e : CriticalSquareExit r) :
    ¬∃ x, criticalCenteredEmbedding h x = criticalExitOuter h e := by
  rintro ⟨x,hx⟩
  have h1 := congrArg (fun z : Site (2*R+1) => z.1.val) hx
  have h2 := congrArg (fun z : Site (2*R+1) => z.2.val) hx
  have hx₁ := x.1.isLt
  have hx₂ := x.2.isLt
  unfold criticalExitOuter at h1 h2
  split_ifs at h1 h2 <;> simp only [criticalCenteredEmbedding, Function.Embedding.coeFn_mk] at h1 h2 <;> omega

theorem criticalExit_is_adjacent {r R : ℕ} (h : r < R) (e : CriticalSquareExit r) :
    adjacent .free (criticalCenteredEmbedding h (criticalExitInner r e))
      (criticalExitOuter h e) = true := by
  unfold criticalExitInner criticalExitOuter
  split_ifs <;>
    simp [adjacent,coordinateNeighbor,criticalCenteredEmbedding,Fin.ext_iff] <;>
    omega

theorem criticalCenteredEmbedding_range_iff {r R : ℕ} (h : r < R)
    (z : Site (2*R+1)) :
    (∃ x, criticalCenteredEmbedding h x = z) ↔
      (R-r ≤ z.1.val ∧ z.1.val ≤ R-r+2*r) ∧
      (R-r ≤ z.2.val ∧ z.2.val ≤ R-r+2*r) := by
  constructor
  · rintro ⟨x,rfl⟩
    have hx₁ := x.1.isLt
    have hx₂ := x.2.isLt
    change ((R-r ≤ R-r+x.1.val) ∧ (R-r+x.1.val ≤ R-r+2*r)) ∧
      ((R-r ≤ R-r+x.2.val) ∧ (R-r+x.2.val ≤ R-r+2*r))
    omega
  · rintro ⟨⟨hz₁,hz₁'⟩,⟨hz₂,hz₂'⟩⟩
    let u : Fin (2*r+1) := ⟨z.1.val-(R-r),by omega⟩
    let v : Fin (2*r+1) := ⟨z.2.val-(R-r),by omega⟩
    refine ⟨(u,v),Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change R-r+(z.1.val-(R-r)) = z.1.val
      omega
    · change R-r+(z.2.val-(R-r)) = z.2.val
      omega

/-- Every genuine crossing bond is one of the four enumerated faces.
Its interior endpoint is the precise boundary spin, not a larger
enclosing face. -/
theorem criticalFaces_complete {r R : ℕ} (h : r < R)
    (x : Site (2*r+1)) (z : Site (2*R+1))
    (hz : ¬ ∃ u, criticalCenteredEmbedding h u = z)
    (ha : adjacent .free (criticalCenteredEmbedding h x) z = true) :
    ∃ e : CriticalSquareExit r, criticalExitInner r e = x ∧ criticalExitOuter h e = z := by
  have hz' := fun hi => hz ((criticalCenteredEmbedding_range_iff h z).mpr hi)
  have hx₁ := x.1.isLt
  have hx₂ := x.2.isLt
  simp only [adjacent,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    coordinateNeighbor,Fin.ext_iff,criticalCenteredEmbedding,Function.Embedding.coeFn_mk] at ha
  rcases ha.2 with ⟨h₁,hd₂⟩ | ⟨h₂,hd₁⟩
  · have h₁' : R-r+x.1.val = z.1.val := h₁
    have hd₂' : R-r+x.2.val+1 = z.2.val ∨ z.2.val+1 = R-r+x.2.val := by
      exact of_decide_eq_true hd₂
    rcases hd₂' with hd₂'|hd₂'
    · have hx : x.2.val = 2*r := by
        by_contra! hh
        apply hz'
        omega
      refine ⟨(3,x.1),?_,?_⟩
      · apply Prod.ext <;> apply Fin.ext <;> simp [criticalExitInner, hx]
      · apply Prod.ext <;> apply Fin.ext
        · simpa [criticalExitOuter] using h₁'
        · simp [criticalExitOuter]
          omega
    · have hx : x.2.val = 0 := by
        by_contra! hh
        apply hz'
        omega
      refine ⟨(2,x.1),?_,?_⟩
      · apply Prod.ext <;> apply Fin.ext <;> simp [criticalExitInner, hx]
      · apply Prod.ext <;> apply Fin.ext
        · simpa [criticalExitOuter] using h₁'
        · simp [criticalExitOuter]
          omega
  · have h₂' : R-r+x.2.val = z.2.val := h₂
    have hd₁' : R-r+x.1.val+1 = z.1.val ∨ z.1.val+1 = R-r+x.1.val := by
      exact of_decide_eq_true hd₁
    rcases hd₁' with hd₁'|hd₁'
    · have hx : x.1.val = 2*r := by
        by_contra! hh
        apply hz'
        omega
      refine ⟨(1,x.2),?_,?_⟩
      · apply Prod.ext <;> apply Fin.ext <;> simp [criticalExitInner, hx]
      · apply Prod.ext <;> apply Fin.ext
        · simp [criticalExitOuter]
          omega
        · simpa [criticalExitOuter] using h₂'
    · have hx : x.1.val = 0 := by
        by_contra! hh
        apply hz'
        omega
      refine ⟨(0,x.2),?_,?_⟩
      · apply Prod.ext <;> apply Fin.ext <;> simp [criticalExitInner, hx]
      · apply Prod.ext <;> apply Fin.ext
        · simp [criticalExitOuter]
          omega
        · simpa [criticalExitOuter] using h₂'

/-- The four exterior rows and columns are disjoint, and the free
coordinate singles out the unique outward crossing bond on each face. -/
theorem criticalExitOuter_injective {r R : ℕ} (h : r < R) :
    Function.Injective (criticalExitOuter h) := by
  intro e f hef
  have he : e.2.val < 2*r+1 := e.2.isLt
  have hf : f.2.val < 2*r+1 := f.2.isLt
  have he' : e.1.val < 4 := e.1.isLt
  have hf' : f.1.val < 4 := f.1.isLt
  have h₁ := congrArg (fun z : Site (2*R+1) => z.1.val) hef
  have h₂ := congrArg (fun z : Site (2*R+1) => z.2.val) hef
  apply Prod.ext <;> apply Fin.ext <;>
    unfold criticalExitOuter at h₁ h₂ <;>
    split_ifs at h₁ h₂ <;> dsimp at h₁ h₂ <;> omega

theorem criticalFaces_complete_unique {r R : ℕ} (h : r < R)
    (x : Site (2*r+1)) (z : Site (2*R+1))
    (hz : ¬ ∃ u, criticalCenteredEmbedding h u = z)
    (ha : adjacent .free (criticalCenteredEmbedding h x) z = true) :
    ∃! e : CriticalSquareExit r, criticalExitInner r e = x ∧ criticalExitOuter h e = z := by
  obtain ⟨e, he⟩ := criticalFaces_complete h x z hz ha
  exact ⟨e, he, fun f hf => criticalExitOuter_injective h (hf.2.trans he.2.symm)⟩

theorem criticalCenteredEmbedding_adjacent_iff {r R : ℕ} (h : r < R)
    (x y : Site (2*r+1)) :
    adjacent .free (criticalCenteredEmbedding h x) (criticalCenteredEmbedding h y) =
      adjacent .free x y := by
  have hne : (criticalCenteredEmbedding h x ≠ criticalCenteredEmbedding h y) ↔ x ≠ y :=
    not_congr (criticalCenteredEmbedding h).injective.eq_iff
  simp only [adjacent, hne, coordinateNeighbor]
  have hx₁ : (((criticalCenteredEmbedding h x).1 : ℕ)) = R-r+x.1.val := rfl
  have hx₂ : (((criticalCenteredEmbedding h x).2 : ℕ)) = R-r+x.2.val := rfl
  have hy₁ : (((criticalCenteredEmbedding h y).1 : ℕ)) = R-r+y.1.val := rfl
  have hy₂ : (((criticalCenteredEmbedding h y).2 : ℕ)) = R-r+y.2.val := rfl
  have p₁ : R-r+x.1.val = R-r+y.1.val ↔ x.1.val = y.1.val := by omega
  have p₂ : R-r+x.2.val = R-r+y.2.val ↔ x.2.val = y.2.val := by omega
  have q₁ : (R-r+x.1.val+1 = R-r+y.1.val ∨ R-r+y.1.val+1 = R-r+x.1.val) ↔
      (x.1.val+1 = y.1.val ∨ y.1.val+1 = x.1.val) := by omega
  have q₂ : (R-r+x.2.val+1 = R-r+y.2.val ∨ R-r+y.2.val+1 = R-r+x.2.val) ↔
      (x.2.val+1 = y.2.val ∨ y.2.val+1 = x.2.val) := by omega
  simp only [Fin.ext_iff, hx₁, hx₂, hy₁, hy₂, p₁, p₂, q₁, q₂]

/-- The exact mixed adjacency of the split square, with no omitted
or duplicated crossing bonds. -/
theorem criticalSplit_mixed_adjacent {r R : ℕ} (h : r < R)
    (x : Site (2*r+1)) (z : criticalSquareBoxComplement h) :
    adjacent .free (criticalCenteredEmbedding h x) z.val = true ↔
      ∃! e : CriticalSquareExit r, criticalExitInner r e = x ∧ criticalExitOuter h e = z.val := by
  constructor
  · exact criticalFaces_complete_unique h x z.val z.property
  · rintro ⟨e, ⟨h₁,h₂⟩, _⟩
    simpa only [h₁,h₂] using criticalExit_is_adjacent h e

end TFIMCKG
