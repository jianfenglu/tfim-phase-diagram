module
public import TFIMCKG.Unconditional.Agreement.PinEmbedding
public import TFIMCKG.Unconditional.Agreement.BridgeMean

/-! Compare the excess of the plus-pinned law over the free law on
one bond of a translated inner domain, including the Trotter lift. -/
@[expose] public noncomputable section
namespace TFIMCKG.Agreement
open scoped Classical BigOperators
open TFIMCKG.Sharpness.Law

variable {V W E F : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

private theorem free_bit_mono (ev : V ↪ W) (ee : E ↪ F) (s d : E → V) (S D : F → W)
    (J : E → ℝ) (K : F → ℝ)
    (hi : ∀ e, (ev (s e) = S (ee e) ∧ ev (d e) = D (ee e)) ∨
      (ev (s e) = D (ee e) ∧ ev (d e) = S (ee e)))
    (hJ : ∀ i, J i = K (ee i)) (hK : ∀ i, 0 ≤ K i) (i : E) :
    fkFreeAverage s d J (bit i) ≤ fkFreeAverage S D K (bit (ee i)) := by
  have h := orderedFKAverage_injective_decreasing ev ee s d S D J K hi hJ hK
    (fun a => -bit i a) (fun _ _ h => neg_le_neg (bit_mono i h))
    (fun a => (neg_nonpos.mpr (bit_nonneg i a)).trans zero_le_one)
  simp only [fkFreeAverage, mul_neg, Finset.sum_neg_distrib, neg_div, neg_le_neg_iff] at h
  exact h

private theorem pin_bit_anti (ev : V ↪ W) (ee : E ↪ F) (s d : E → V) (S D : F → W)
    (P : Set V) (T Q : Set W) (J : E → ℝ) (K : F → ℝ)
    (hi : ∀ e, (ev (s e) = S (ee e) ∧ ev (d e) = D (ee e)) ∨
      (ev (s e) = D (ee e) ∧ ev (d e) = S (ee e)))
    (hp : ∀ x, ev x ∈ Q ↔ x ∈ P) (hv : ∀ y, (¬ ∃ x, ev x = y) → y ∈ Q)
    (he : ∀ j, (¬ ∃ i, ee i = j) → S j ∈ Q ∧ D j ∈ Q)
    (ht : T ⊆ Q) (ht' : T.Nonempty) (hJ : ∀ i, J i = K (ee i)) (hK : ∀ i, 0 ≤ K i) (i : E) :
    orderedFKPinSetMean S D K T (bit (ee i)) ≤ orderedFKPinSetMean s d J P (bit i) := by
  rw [← orderedFKPinSetMean_restrict ev ee s d S D P Q J K hi hp hv he hJ]
  exact orderedFKPinSetMean_mono S D K hK T Q ht' ht (bit (ee i)) (bit_nonneg _) (bit_mono _)

/-- The gap of a spatial mesh bit decreases under extension of the domain
when the inner boundary contains every site incident to a new bond. -/
theorem meshEdge_sub_embed (M : ℕ) (ev : V ↪ W) (ee : E ↪ F)
    (s d : E → V) (S D : F → W) (P : Set V) (T Q : Set W)
    (hi : ∀ e, (ev (s e) = S (ee e) ∧ ev (d e) = D (ee e)) ∨
      (ev (s e) = D (ee e) ∧ ev (d e) = S (ee e)))
    (hp : ∀ x, ev x ∈ Q ↔ x ∈ P) (hv : ∀ y, (¬ ∃ x, ev x = y) → y ∈ Q)
    (he : ∀ j, (¬ ∃ i, ee i = j) → S j ∈ Q ∧ D j ∈ Q)
    (ht : T ⊆ Q) (ht' : T.Nonempty) {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g)
    (e : E) (t : Fin (M+1)) :
    meshEdge M S D T K g (.inl (ee e,t)) - meshEdge M S D ∅ K g (.inl (ee e,t)) ≤
      meshEdge M s d P K g (.inl (e,t)) - meshEdge M s d ∅ K g (.inl (e,t)) := by
  let r := Function.Embedding.refl (Fin (M+1))
  let v := ev.prodMap r
  let f := (ee.prodMap r).sumMap v
  let J : GraphFKEdge V E M → ℝ := graphFKCoupling M (fun _ => K) g
  let H : GraphFKEdge W F M → ℝ := graphFKCoupling M (fun _ => K) g
  let A : Set (GraphFKVertex W M) := Prod.fst ⁻¹' Q
  have hc (i : GraphFKEdge V E M) :
      (v (graphFKSrc s i) = graphFKSrc S (f i) ∧ v (graphFKDst d i) = graphFKDst D (f i)) ∨
      (v (graphFKSrc s i) = graphFKDst D (f i) ∧ v (graphFKDst d i) = graphFKSrc S (f i)) := by
    rcases i with ⟨i,u⟩|⟨i,u⟩
    · rcases hi i with ⟨hl,hr⟩|⟨hl,hr⟩
      · exact .inl ⟨congrArg (fun x => (x,u)) hl, congrArg (fun x => (x,u)) hr⟩
      · exact .inr ⟨congrArg (fun x => (x,u)) hl, congrArg (fun x => (x,u)) hr⟩
    · exact .inl ⟨rfl, rfl⟩
  have hJ (i : GraphFKEdge V E M) : J i = H (f i) := by
    rcases i with ⟨i,u⟩|⟨i,u⟩ <;> rfl
  have hH : ∀ i, 0 ≤ H i := graphFKCoupling_nonneg M _ g hg fun _ => hK
  have hv' (y : GraphFKVertex W M) (hy : ¬ ∃ x, v x = y) : y ∈ A := by
    rcases y with ⟨y,u⟩
    apply hv y
    rintro ⟨x,rfl⟩
    exact hy ⟨(x,u), rfl⟩
  have he' (j : GraphFKEdge W F M) (hj : ¬ ∃ i, f i = j) :
      graphFKSrc S j ∈ A ∧ graphFKDst D j ∈ A := by
    rcases j with ⟨j,u⟩|⟨y,u⟩
    · apply he j
      rintro ⟨i,rfl⟩
      exact hj ⟨.inl (i,u), rfl⟩
    · have hy : y ∈ Q := by
        apply hv y
        rintro ⟨x,rfl⟩
        exact hj ⟨.inr (x,u), rfl⟩
      exact ⟨hy,hy⟩
  have ht₀ : (Prod.fst ⁻¹' T : Set (GraphFKVertex W M)).Nonempty :=
    ⟨(ht'.choose,0), ht'.choose_spec⟩
  rw [meshEdge_free, meshEdge_free]
  exact sub_le_sub
    (pin_bit_anti v f _ _ _ _ (Prod.fst ⁻¹' P) (Prod.fst ⁻¹' T) A J H hc
      (fun x => hp x.1) hv' he' (Set.preimage_mono ht) ht₀ hJ hH (.inl (e,t)))
    (free_bit_mono v f _ _ _ _ J H hc hJ hH (.inl (e,t)))

end TFIMCKG.Agreement
