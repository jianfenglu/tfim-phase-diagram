module

public import TFIMCKG.Unconditional.Unique.Conditional
public import TFIMCKG.Unconditional.Unique.Response
public import TFIMCKG.Unconditional.Unique.Path

/-!
# The finite dyadic observable and its conditional expectation

A local rectangle may be embedded into a larger graph and the vertices
of that graph may then be collapsed. The observable only uses dyadic
coordinates of the original links, whose labels survive the collapse.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Unique
open scoped Classical

variable {V W E F T : Type} {M n w : ℕ} {K g : ℝ}

def estimate (M n w : ℕ) (K g : ℝ) (S : Finset ((E ⊕ V) × ℕ)) (bits : S → Bool) : ℝ :=
  ∏ z : S, response M n w K g (orderedFKTagIsDeath z.val.1)
    (if bits z = orderedFKTagIsDeath z.val.1 then 1 else 0)

theorem estimate_bound (hM : M+1 = 2^n*w) (hK : 0 < K) (hg : 0 < g)
    (S : Finset ((E ⊕ V) × ℕ)) (bits : S → Bool) :
    |estimate M n w K g S bits| ≤ cap n K g ^ S.card := by
  unfold estimate
  rw [Finset.abs_prod]
  have h : (cap n K g)^S.card = ∏ _z : S, cap n K g := by simp
  rw [h]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro z _
  exact abs_response hM hK hg _ (by split <;> simp)

def linkMean (M n w : ℕ) (K g : ℝ) (s d : E → V)
    (q : V → Fin (M+1) → Bool) : (E ⊕ V) × ℕ → ℝ
  | (.inl e,j) => bridgeValue M n w K g j (q (s e)) (q (d e))
  | (.inr x,j) => rodValue M n w K g j (q x)

def coord (f : V ↪ W) (e : E ↪ F) (n : ℕ) (z : (E ⊕ V) × ℕ) :
    OrderedFKDyadicIndex (F ⊕ W) := (e.sumMap f z.1, n, z.2)

private def block (f : V ↪ W) (e : E ↪ F) (M n : ℕ) (z : (E ⊕ V) × ℕ) :
    Finset (GraphFKEdge W F M) :=
  (band M n z.2).image (orderedFKTaggedMeshCell (e.sumMap f z.1))

variable [Fintype W] [Fintype F]

private theorem blocks_disjoint (hM : M+1 = 2^n*w)
    (f : V ↪ W) (e : E ↪ F) {z z' : (E ⊕ V) × ℕ} (hne : z ≠ z') :
    Disjoint (block f e M n z) (block f e M n z') := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hv
  obtain rfl := orderedFKTaggedMeshCell_inj_time he
  have hz := (e.sumMap f).injective (orderedFKTaggedMeshCell_inj_tag he)
  exact (Finset.disjoint_left.mp (band_disjoint hM (fun h => hne (Prod.ext hz.symm h)))) hi hk

private def vacant : GraphFKEdge W F M → Bool := fun a => !(orderedFKMeshMarkBit a)

private theorem clear_code (f : V ↪ W) (e : E ↪ F) (n : ℕ) (z : (E ⊕ V) × ℕ)
    (ω : GraphFKEdge W F M → Bool) :
    clear vacant ω (block f e M n z) =
      if orderedFKMeshDyadicCode M ω (coord f e n z) = orderedFKTagIsDeath z.1 then 1 else 0 := by
  have h : (∀ a ∈ block f e M n z, ω a = vacant a) ↔
      ¬ orderedFKMeshDyadicOccupies M ω (coord f e n z) := by
    rw [orderedFKDyadicMeshWindowCells_hasMark_iff]
    unfold block
    simp only [Finset.forall_mem_image, orderedFKTaggedMeshCell_hasMark, not_exists,
      not_and, vacant]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    exact Bool.eq_not_iff
  have htag : orderedFKTagIsDeath (coord f e n z).1 = orderedFKTagIsDeath z.1 := by
    rcases z with ⟨a|a,j⟩ <;> rfl
  rw [clear_eq]
  simp only [h]
  by_cases hm : orderedFKMeshDyadicOccupies M ω (coord f e n z) <;>
    cases ht : orderedFKTagIsDeath z.1 <;> simp [orderedFKMeshDyadicCode, htag, ht, hm]


variable (s d : E → V) (s' d' : F → W) (f : V ↪ W) (e : E ↪ F)
    (hi : ∀ i, (f (s i) = s' (e i) ∧ f (d i) = d' (e i)) ∨
      (f (s i) = d' (e i) ∧ f (d i) = s' (e i))) (π : GraphFKVertex W M → T)

include hi

private theorem one_block (n w : ℕ) (K : ℝ) (hg : 0 < g)
    (σ : T → Bool) (z : (E ⊕ V) × ℕ) :
    response M n w K g (orderedFKTagIsDeath z.1)
      (∏ a ∈ block f e M n z, bernoulliBitMass
        (openProb (π ∘ graphFKSrc s') (π ∘ graphFKDst d') (graphFKCoupling M (fun _ => K) g) σ a)
          (vacant a)) =
      linkMean M n w K g s d (fun x i => σ (π (f x, i))) z := by
  rw [block, Finset.prod_image (fun _ _ _ _ h => orderedFKTaggedMeshCell_inj_time h)]
  rcases z with ⟨u|x,j⟩
  · rw [linkMean, bridgeValue]
    apply congrArg (response M n w K g false)
    refine Finset.prod_congr rfl fun i _ => ?_
    have he : σ (π (s' (e u),i)) = σ (π (d' (e u),i)) ↔
        σ (π (f (s u),i)) = σ (π (f (d u),i)) := by
      rcases hi u with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [h₁,h₂]
      · rw [h₁,h₂,eq_comm]
    change 1 - (if σ (π (s' (e u),i)) = σ (π (d' (e u),i)) then
      1 - Real.exp (-2 * (K / ((M+1:ℕ):ℝ))) else 0) = _
    simp only [he, Nat.cast_add, Nat.cast_one]
    split <;> ring
  · rw [linkMean, rodValue]
    apply congrArg (response M n w K g true)
    refine Finset.prod_congr rfl fun i _ => ?_
    change (if σ (π (f x,i)) = σ (π (f x,i+1)) then
      graphMeshTrotterOpen (V:=W) M (fun _ : F => K) g (.inr (f x,i)) else 0) = _
    rw [graphMeshTrotterOpen_temporal M _ g hg]

theorem joint_estimate (hM : M+1 = 2^n*w) (K : ℝ) (hg : 0 < g)
    (σ : T → Bool) (S : Finset ((E ⊕ V) × ℕ)) :
    letI : DecidableEq (GraphFKEdge W F M) := fun x y => Classical.propDecidable (x = y)
    let J := graphFKCoupling (V := W) M (fun _ : F => K) g
    let Wt := fkJointWeight (π ∘ graphFKSrc s') (π ∘ graphFKDst d') J
    (∑ ω, Wt ω σ * estimate M n w K g S
      (fun z => orderedFKMeshDyadicCode M ω (coord f e n z.val))) =
      (∑ ω, Wt ω σ) * ∏ z ∈ S, linkMean M n w K g s d (fun x i => σ (π (f x, i))) z := by
  intro J Wt
  let B (z : S) := block f e M n z.val
  have hB : Set.PairwiseDisjoint (↑(Finset.univ : Finset S)) B := by
    intro z _ z' _ h
    exact blocks_disjoint hM f e (fun h' => h (Subtype.ext h'))
  have h := joint_blocks (π ∘ graphFKSrc s') (π ∘ graphFKDst d') J σ Finset.univ B hB
    vacant (fun z => slope M n w K g (orderedFKTagIsDeath z.val.1))
    (fun z => offset n K (orderedFKTagIsDeath z.val.1))
  simp only [B, J, clear_code, ← response.eq_def, one_block s d s' d' f e hi π n w K hg,
    Finset.prod_coe_sort] at h
  exact h

end TFIMCKG.Unique
