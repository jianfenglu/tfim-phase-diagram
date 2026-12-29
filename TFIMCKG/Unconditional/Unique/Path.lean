module

public import TFIMCKG.OrderedRectSpatial

/-!
# A finite set of coarse links for a pair of spin observations

We travel down to the zero time slice, cross the spatial rectangle,
then ascend to the second observation. Repeated links cancel, so each
remaining block of fine edges is read only once.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Unique
open scoped Classical symmDiff

private theorem prod_signs {I : Type} [DecidableEq I] (S T : Finset I) (f : I → ℝ)
    (h : ∀ i, f i * f i = 1) :
    (∏ i ∈ S ∆ T, f i) = (∏ i ∈ S, f i) * ∏ i ∈ T, f i := by
  have hd : Disjoint (S ∆ T) (S ∩ T) := disjoint_symmDiff_inf S T
  have he : S ∆ T ∪ (S ∩ T) = S ∪ T := symmDiff_sup_inf S T
  rw [← Finset.prod_union_inter, ← he, Finset.prod_union hd, mul_assoc,
    ← Finset.prod_mul_distrib]
  simp [h]

variable {V E : Type}

def valid (n : ℕ) (z : (E ⊕ V) × ℕ) : Prop :=
  z.2 < 2^n ∧ ∀ e, z.1 = .inl e → z.2 = 0

def sign (s d : E → V) (q : V → ℕ → Bool) : (E ⊕ V) × ℕ → ℝ
  | (.inl e, j) => spin (q (s e) j) * spin (q (d e) j)
  | (.inr x, j) => spin (q x j) * spin (q x (j+1))

def pair (s d : E → V) (n : ℕ) (u v : V × ℕ) : Prop :=
  ∃ S : Finset ((E ⊕ V) × ℕ), (∀ z ∈ S, valid n z) ∧
    ∀ q : V → ℕ → Bool, (∏ z ∈ S, sign s d q z) = spin (q u.1 u.2) * spin (q v.1 v.2)

private theorem spin_unit (t : Bool) : spin t * spin t = 1 := by
  cases t <;> norm_num [spin]

private theorem sign_unit (s d : E → V) (q : V → ℕ → Bool) (z : (E ⊕ V) × ℕ) :
    sign s d q z * sign s d q z = 1 := by
  rcases z with ⟨e|x,j⟩ <;> rw [sign, mul_mul_mul_comm, spin_unit, spin_unit, one_mul]

variable {s d : E → V} {n : ℕ} {u v r : V × ℕ}

theorem pair.refl (s d : E → V) (n : ℕ) (u : V × ℕ) : pair s d n u u :=
  ⟨∅, by simp, fun _ => by rw [Finset.prod_empty, spin_unit]⟩

theorem pair.symm (h : pair s d n u v) : pair s d n v u := by
  obtain ⟨S, hv, he⟩ := h
  exact ⟨S, hv, fun q => (he q).trans (mul_comm _ _)⟩

theorem pair.trans (h : pair s d n u v) (h' : pair s d n v r) : pair s d n u r := by
  obtain ⟨S, hS, he⟩ := h
  obtain ⟨T, hT, he'⟩ := h'
  refine ⟨S ∆ T, fun z hz => ?_, fun q => ?_⟩
  · exact (Finset.mem_union.mp (Finset.symmDiff_subset_union hz)).elim (hS z) (hT z)
  · rw [prod_signs S T _ (sign_unit s d q), he, he', mul_assoc, ← mul_assoc (spin (q v.1 v.2)),
      spin_unit, one_mul]

private theorem time (s d : E → V) (n : ℕ) (x : V) (a : ℕ) (ha : a < 2^n) :
    pair s d n (x,0) (x,a) := by
  induction a with
  | zero => exact pair.refl _ _ _ _
  | succ a ih =>
    refine (ih (by omega)).trans ⟨{(.inr x,a)}, ?_, ?_⟩
    · simp [valid, show a < 2^n by omega]
    · intro q
      rw [Finset.prod_singleton]
      rfl

private theorem space {l h : ℕ} (n : ℕ) (x y : OrderedRectSite l h) :
    pair orderedRectBondSrc orderedRectBondDst n (x,0) (y,0) := by
  let P : OrderedRectSite l h → Prop := orderedRectExterior (l+1) 0 1 0
  have hP (z : OrderedRectSite l h) : P z := Or.inl z.1.isLt
  have H : orderedRectExteriorPath P x y :=
    orderedRectExterior_connected (Nat.succ_pos _) (by decide) (hP x) (hP y)
  induction H with
  | refl x => exact pair.refl _ _ _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'
  | rel x y hxy =>
    obtain ⟨e, rfl, rfl⟩ := orderedRectForward_has_bond hxy.2.2
    refine ⟨{(.inl e,0)}, ?_, ?_⟩
    · simp [valid, show 0 < 2^n by positivity]
    · intro q
      rw [Finset.prod_singleton]
      rfl

theorem rectangle_pair {l h : ℕ} (n : ℕ) (x y : OrderedRectSite l h)
    {a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) :
    pair orderedRectBondSrc orderedRectBondDst n (x,a) (y,b) :=
  ((time _ _ n x a ha).symm.trans (space n x y)).trans (time _ _ n y b hb)

end TFIMCKG.Unique
