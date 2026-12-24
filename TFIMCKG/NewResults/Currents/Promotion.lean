module

public import TFIMCKG.NewResults.Currents.Energy
public import TFIMCKG.OrderedGraphTrotter

/-!
# Whole rods and simultaneous screening trials

I.2.2, pp. 108–109. We can test full rods directly under the
conditional law. The event tested alongside a trial must ignore
the trial rods. No independence of actual bond states is used.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped Classical

theorem BondFloor.batch {E : Type} [Fintype E] {μ : (E → Bool) → ℝ} {p : ℝ}
    (hp : 0 ≤ p) (S : Finset E) (hf : ∀ e ∈ S, BondFloor μ e p)
    (A : (E → Bool) → Prop) (ha : ∀ e ∈ S, orderedFKDoesNotRead A e) :
    p ^ S.card * orderedMeasuredEventMass μ A ≤
      orderedMeasuredEventMass μ (fun ω => A ω ∧ ∀ e ∈ S, ω e = true) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S he ih =>
    let B (ω) := A ω ∧ ∀ i ∈ S, ω i = true
    have hb : orderedFKDoesNotRead B e := by
      intro ω b
      simp only [B,ha e (Finset.mem_insert_self _ _) ω b]
      apply and_congr_right
      intro _
      exact forall_congr' fun i => forall_congr' fun hi =>
        by rw [Function.update_of_ne (show i ≠ e from fun heq => he (heq ▸ hi))]
    have h := hf e (Finset.mem_insert_self _ _) B hb
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    rw [Finset.card_insert_of_notMem he,pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left hs hp).trans (h.trans_eq ?_)
    congr 1
    funext ω
    simp only [B,Finset.forall_mem_insert]
    apply propext
    tauto

variable {R E : Type} {M : ℕ} {g : ℝ}

def allVertical (S : Finset R) (ω : GraphFKEdge R E M → Bool) : Prop :=
  ∀ r ∈ S, ∀ t, ω (.inr (r,t)) = true

def offRods (S : Finset R) (A : (GraphFKEdge R E M → Bool) → Prop) : Prop :=
  ∀ r ∈ S, ∀ t, orderedFKDoesNotRead A (.inr (r,t))

variable [Fintype R] [Fintype E]

def TemporalFloor (μ : (GraphFKEdge R E M → Bool) → ℝ) (g : ℝ) : Prop :=
  ∀ r t, BondFloor μ (.inr (r,t)) (Real.exp (-4*(g / (↑(M+1:ℕ):ℝ))))

theorem supportWeight_temporalFloor (s d : E → R) (M : ℕ) (J : E → ℝ) (hg : 0 < g)
    (Q : GraphFKEdge R E M → Bool) :
    TemporalFloor (supportWeight (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) Q) g :=
  fun _ _ => supportWeight_temporal_floor _ _ _ Q _ (by positivity : 0 < g/(↑(M+1:ℕ):ℝ)) rfl

variable [DecidableEq R] [DecidableEq E] {μ : (GraphFKEdge R E M → Bool) → ℝ}

theorem TemporalFloor.batch (hf : TemporalFloor μ g)
    (S : Finset R) (A : (GraphFKEdge R E M → Bool) → Prop) (ha : offRods S A) :
    Real.exp (-4*g) ^ S.card * orderedMeasuredEventMass μ A ≤
      orderedMeasuredEventMass μ (fun ω => A ω ∧ allVertical S ω) := by
  let f : GraphFKVertex R M ↪ GraphFKEdge R E M := ⟨Sum.inr,Sum.inr_injective⟩
  let T := (S ×ˢ (Finset.univ : Finset (Fin (M+1)))).map f
  let p := Real.exp (-4*(g / (↑(M+1:ℕ):ℝ)))
  have ht (e) : e ∈ T ↔ ∃ r ∈ S, ∃ t : Fin (M+1), Sum.inr (r,t) = e := by
    simp [T,f,Finset.mem_map]
  have hb (e) (he : e ∈ T) : BondFloor μ e p := by
    obtain ⟨r,_,t,rfl⟩ := (ht e).mp he
    exact hf r t
  have hd (e) (he : e ∈ T) : orderedFKDoesNotRead A e := by
    obtain ⟨r,hr,t,rfl⟩ := (ht e).mp he
    exact ha r hr t
  have hp : p ^ T.card = Real.exp (-4*g) ^ S.card := by
    simp only [T,Finset.card_map,Finset.card_product,Finset.card_univ,Fintype.card_fin,
      p,← Real.exp_nat_mul,Nat.cast_mul]
    congr 1
    field_simp
  rw [← hp]
  have h := BondFloor.batch (Real.exp_pos _).le T hb A hd
  rw [Subsingleton.elim (fun a b : GraphFKEdge R E M => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (GraphFKEdge R E M))] at h
  refine h.trans_eq ?_
  congr 1
  funext ω
  apply propext
  apply and_congr_right
  intro _
  constructor
  · exact fun hu r hr t => hu _ ((ht _).mpr ⟨r,hr,t,rfl⟩)
  · intro hu e he
    obtain ⟨r,hr,t,rfl⟩ := (ht e).mp he
    exact hu r hr t

theorem TemporalFloor.closed (hf : TemporalFloor μ g)
    (r : R) (t : Fin (M+1)) {A : (GraphFKEdge R E M → Bool) → Prop}
    (ha : orderedFKDoesNotRead A (.inr (r,t))) :
    orderedMeasuredEventMass μ (fun ω => A ω ∧ ω (.inr (r,t)) = false) ≤
      (1 - Real.exp (-4*(g / (↑(M+1:ℕ):ℝ)))) * orderedMeasuredEventMass μ A := by
  have h := (hf r t).closed A ha
  rw [Subsingleton.elim (fun a b : GraphFKEdge R E M => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (GraphFKEdge R E M))] at h
  exact h

omit [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E] in
theorem offRods.and {S : Finset R} {A B : (GraphFKEdge R E M → Bool) → Prop}
    (ha : offRods S A) (hb : offRods S B) : offRods S (fun ω => A ω ∧ B ω) :=
  fun r hr t ω b => and_congr (ha r hr t ω b) (hb r hr t ω b)

omit [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E] in
theorem offRods.allVertical {S T : Finset R} (hd : Disjoint S T) :
    offRods S (TFIMCKG.allVertical (M := M) (E := E) T) := by
  intro r hr t ω b
  rw [Subsingleton.elim (fun a b : GraphFKEdge R E M => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (GraphFKEdge R E M))]
  unfold TFIMCKG.allVertical
  refine forall_congr' fun q => forall_congr' fun hq => forall_congr' fun i => ?_
  rw [Function.update_of_ne (by
    intro h
    have he : q = r := congrArg Prod.fst (Sum.inr.inj h)
    exact Finset.disjoint_left.mp hd hr (he ▸ hq))]

theorem TemporalFloor.entire (hμ : ∀ ω, 0 ≤ μ ω) (hf : TemporalFloor μ g)
    (hg : 0 ≤ g) (S : Finset R) {n : ℕ} (hn : S.card ≤ n) :
    Real.exp (-4*g) ^ n * (∑ ω, μ ω) ≤ orderedMeasuredEventMass μ (allVertical S) := by
  have hm := hf.batch S (fun _ => True) (fun _ _ _ _ _ => Iff.rfl)
  simp only [orderedMeasuredEventMass,ite_true,true_and] at hm
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith : -4*g ≤ 0)) hn) (Finset.sum_nonneg fun ω _ => hμ ω)).trans hm

/-- If each two-rod trial succeeds with a fixed probability even after
the other rods are known, then failure at n disjoint trials costs an
n-th power. A new trial is selected only after excluding earlier rods. -/
theorem TemporalFloor.trials (hμ : ∀ ω, 0 ≤ μ ω) (hf : TemporalFloor μ g)
    (hg : 0 ≤ g) (b : ℕ) (B : (GraphFKEdge R E M → Bool) → Prop)
    (ht : ∀ T : Finset R, T.card < b →
      ∃ S : Finset R, S.card ≤ 2 ∧ Disjoint S T ∧ ∀ ω, allVertical S ω → B ω)
    (n : ℕ) (T : Finset R) (hn : T.card + 2*n ≤ b)
    (A : (GraphFKEdge R E M → Bool) → Prop)
    (ha : ∀ S, Disjoint S T → offRods S A) :
    orderedMeasuredEventMass μ (fun ω => A ω ∧ ¬B ω) ≤
      (1 - Real.exp (-4*g)^2)^n * orderedMeasuredEventMass μ A := by
  induction n generalizing T A with
  | zero =>
    rw [pow_zero, one_mul]
    exact orderedMeasuredEventMass_mono μ hμ fun _ h => h.1
  | succ n ih =>
    obtain ⟨S,hs,hd,hb⟩ := ht T (by omega)
    let A' (ω) := A ω ∧ ¬allVertical S ω
    have hA : ∀ R', Disjoint R' (S ∪ T) → offRods R' A' := by
      intro R' h
      obtain ⟨h₁,h₂⟩ := Finset.disjoint_union_right.mp h
      exact (ha R' h₂).and (fun i hi t ω c => (offRods.allVertical h₁ i hi t ω c).not)
    have hp : orderedMeasuredEventMass μ A' ≤
        (1 - Real.exp (-4*g)^2) * orderedMeasuredEventMass μ A := by
      have h := hf.batch S A (ha S hd)
      have h' := (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one
        (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith : -4*g ≤ 0)) hs)
        (orderedMeasuredEventMass_nonneg μ hμ A)).trans h
      unfold A'
      linarith only [h', orderedMeasuredEventMass_split μ A (allVertical S)]
    have hc : (S ∪ T).card + 2*n ≤ b := by
      have := Finset.card_union_le S T
      omega
    have hz : 0 ≤ 1 - Real.exp (-4*g)^2 := sub_nonneg.mpr (pow_le_one₀
      (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith : -4*g ≤ 0)))
    rw [pow_succ, mul_assoc]
    refine (orderedMeasuredEventMass_mono μ hμ ?_).trans
      ((ih _ hc A' hA).trans (mul_le_mul_of_nonneg_left hp (pow_nonneg hz _)))
    exact fun ω h => ⟨⟨h.1,fun hw => h.2 (hb ω hw)⟩,h.2⟩

end TFIMCKG
