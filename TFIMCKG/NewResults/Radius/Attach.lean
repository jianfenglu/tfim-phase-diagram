module

public import TFIMCKG.NewResults.Radius.Box

/-!
# Add one disjoint shell beyond a fixed disk

Appendix J.9.4, p. 141, L5400–5411. The enlarged list is deterministic
and its failure probability is bounded by the old error plus two
escape probabilities, each intersected with failure to weld.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {w n M ℓ r r' s a b : ℕ} [NeZero w] [NeZero n] {K g ρ : ℝ}
  {z : CylinderVertex w n} {A B : Set (CylinderVertex w n)}

def ShellArray.inBox (L : ShellArray K g ρ M ℓ z) (r : ℕ) :=
  ∀ i, L.region i ⊆ centeredBox z r

def ShellArray.empty (K g ρ : ℝ) (M : ℕ) (z : CylinderVertex w n) :
    ShellArray K g ρ M 0 z where
  region := Fin.elim0
  donor := Fin.elim0
  disjoint := fun i => i.elim0
  outer := fun i => i.elim0
  inside := fun i => i.elim0
  bias := fun i => i.elim0

def ShellArray.extend (L : ShellArray K g ρ M ℓ z) (hL : L.inBox r)
    (hra : r ≤ a) (hbs : b ≤ s) (hw : 4*s+4 ≤ w) (hn : 4*s+4 ≤ n)
    (hb : ShellBias K g ρ z (ringEdges M z a b)) :
    ShellArray K g ρ M (ℓ+1) z where
  region := Fin.cons (centeredBox z s \ centeredBox z r) L.region
  donor := Fin.cons (ringEdges M z a b) L.donor
  disjoint := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ hx hy => hx.2 (hL _ hy)
    · exact Set.disjoint_left.mpr fun _ hx hy => hy.2 (hL _ hx)
    exact L.disjoint _ _ fun h => hij (congrArg Fin.succ h)
  outer := by
    intro i
    cases i using Fin.cases
    · exact fun _ hx => centeredBox_outer z hw hn hx.1
    exact L.outer _
  inside := by
    intro i
    cases i using Fin.cases
    · have he : centeredBox z b \ centeredBox z a ⊆ centeredBox z s \ centeredBox z r :=
        fun _ h => ⟨centeredBox_mono z hbs h.1,fun ht => h.2 (centeredBox_mono z hra ht)⟩
      exact fun _ h => ⟨he h.1,he h.2⟩
    exact L.inside _
  bias := by
    intro i
    cases i using Fin.cases
    · exact hb
    exact L.bias _

variable (L : ShellArray K g ρ M ℓ z) (hL : L.inBox r)
    (hra : r ≤ a) (hbs : b ≤ s) (hw : 4*s+4 ≤ w) (hn : 4*s+4 ≤ n)
    (hb : ShellBias K g ρ z (ringEdges M z a b))

theorem ShellArray.inBox_extend (hrs : r ≤ s) :
    (L.extend hL hra hbs hw hn hb).inBox s := by
  intro i
  cases i using Fin.cases
  · exact fun _ h => h.1
  exact (hL _).trans (centeredBox_mono z hrs)

theorem ShellArray.confined_extend {Q} (hc : L.confined Q)
    (hi : ¬ boxExit z r a Q) (ho : ¬ boxExit z b s Q) :
    (L.extend hL hra hbs hw hn hb).confined Q := by
  intro i
  cases i using Fin.cases
  · exact donorConfined_of_no_boxExit hi ho
  exact hc _

/-- Failure accompanied by even one connection between the indicated scales. -/
def boxExitFailure (K g : ℝ) (M : ℕ) (z : CylinderVertex w n)
    (A B : Set (CylinderVertex w n)) (r s : ℕ) :=
  jointDonorProb (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (graphFKCoupling M (cylinderCoupling K K K) g)
    (fun t => ¬ Weld z A B (t.1 ⊔ t.2) ∧ boxExit z r s t.1)

theorem jointDonorProb_union_three {V E : Type} [Fintype V] [Fintype E]
    (u v : E → V) {J : E → ℝ} (hJ : 0 ≤ J)
    {F P Q R : (E → Bool) × (E → Bool) → Prop}
    (h : ∀ t, F t → P t ∨ Q t ∨ R t) :
    jointDonorProb u v J F ≤
      jointDonorProb u v J P + jointDonorProb u v J Q + jointDonorProb u v J R := by
  have hm {F G : (E → Bool) × (E → Bool) → Prop} (he : ∀ t, F t → G t) :
      jointDonorProb u v J F ≤ jointDonorProb u v J G :=
    div_le_div_of_nonneg_right
      (orderedMeasuredEventMass_mono _ (jointDonorWeight_nonneg _ _ _ hJ) he)
      (by rw [sum_jointDonorWeight]; exact (sum_cycleMass_pos _ _ _).le)
  rw [jointDonorProb_split _ _ F P,
    jointDonorProb_split _ _ (fun t => F t ∧ ¬P t) Q, add_assoc]
  refine add_le_add (hm fun _ ht => ht.2) (add_le_add (hm fun _ ht => ht.2) ?_)
  exact hm fun t ht => ((h t ht.1.1).resolve_left ht.1.2).resolve_left ht.2

theorem ShellArray.exitFailure_extend (A B : Set (CylinderVertex w n)) (hK : 0 ≤ K)
    (hg : 0 < g) (hi : r' ≤ a) :
    (L.extend hL hra hbs hw hn hb).exitFailure A B ≤ L.exitFailure A B +
      boxExitFailure K g M z A B r r' + boxExitFailure K g M z A B b s := by
  apply jointDonorProb_union_three _ _
    (graphFKCoupling_nonneg M _ g hg (cylinderCoupling_nonneg hK hK hK))
  rintro t ⟨hf,ht⟩
  by_cases hc : L.confined t.1
  · by_cases hu : boxExit z r r' t.1
    · exact Or.inr (Or.inl ⟨hf,hu⟩)
    refine Or.inr (Or.inr ⟨hf,?_⟩)
    exact Classical.byContradiction fun ho => ht (L.confined_extend hL hra hbs hw hn hb hc
      (fun he => hu (he.mono le_rfl hi)) ho)
  exact Or.inl ⟨hf,hc⟩

theorem ShellArray.exitFailure_empty (K g ρ : ℝ) (M : ℕ) (z : CylinderVertex w n)
    (A B : Set (CylinderVertex w n)) : (ShellArray.empty K g ρ M z).exitFailure A B = 0 := by
  have he (Q) : (ShellArray.empty K g ρ M z).confined Q := fun i => i.elim0
  simp [exitFailure,jointDonorProb,jointMass,orderedMeasuredEventMass,he]

end TFIMCKG
