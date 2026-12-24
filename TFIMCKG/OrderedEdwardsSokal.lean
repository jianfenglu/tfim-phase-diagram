module

public import TFIMCKG.Geometry
public import TFIMCKG.SpinBasis
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

/-! Exact finite Edwards–Sokal expansion on the Trotter multigraph and the
physical two-pin-set crossing identity used in manuscript §3.4. No equality
with the actual Gibbs Born law is asserted before Trotter convergence. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped BigOperators Classical

section FiniteFK

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Unwired physical open connectivity. Pin sets are kept distinct vertices,
not shortcuts available to paths. The input is an edge-indexed graph, allowing
parallel time bonds on the two-slice Trotter circle. -/
def fkIntrinsicConnected (src dst : E → V) (ω : E → Bool) : V → V → Prop :=
  Relation.EqvGen fun x y => ∃ e, ω e = true ∧ src e = x ∧ dst e = y

/-- Every physical open edge has equal spin colors at its endpoints. -/
def fkColorCompatible (src dst : E → V) (ω : E → Bool) (s : V → Bool) : Prop :=
  ∀ e, ω e = true → s (src e) = s (dst e)

omit [Fintype V] [Fintype E] in
theorem fkIntrinsicConnected_color_eq {src dst : E → V} {ω : E → Bool} {s : V → Bool}
    (h : fkColorCompatible src dst ω s) {x y : V} (hxy : fkIntrinsicConnected src dst ω x y) :
    s x = s y := by
  induction hxy with
  | rel a b hab =>
    obtain ⟨e, he, rfl, rfl⟩ := hab
    exact h e he
  | refl => rfl
  | symm _ _ _ hi => exact hi.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- Equivalence relation whose classes are exactly the unwired physical
clusters, including isolated dynamic or pin vertices. -/
def fkClusterSetoid (src dst : E → V) (ω : E → Bool) : Setoid V where
  r := fkIntrinsicConnected src dst ω
  iseqv := ⟨Relation.EqvGen.refl, Relation.EqvGen.symm _ _, Relation.EqvGen.trans _ _ _⟩

/-- Coloring the actual physical clusters is equivalent to making any spin
assignment compatible with all physical open edges. -/
def fkClusterColorEquiv (src dst : E → V) (ω : E → Bool) :
    {s : V → Bool // fkColorCompatible src dst ω s} ≃
      (Quotient (fkClusterSetoid src dst ω) → Bool) where
  toFun s := Quotient.lift s.1 (fun _ _ hxy => fkIntrinsicConnected_color_eq s.2 hxy)
  invFun c := ⟨fun x => c (Quotient.mk _ x), fun e he =>
    congrArg c (Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩))⟩
  left_inv _s := Subtype.ext (funext fun _ => rfl)
  right_inv _c := funext fun q => Quotient.inductionOn q (fun _ => rfl)

/-- The unnormalized product bridge weight. Here the common Boltzmann factor
`prod_e exp(J_e)` is kept separate from the random-cluster weights. -/
def fkBondWeight (J : E → ℝ) (ω : E → Bool) : ℝ :=
  ∏ e, if ω e then 1 - Real.exp (-2 * J e) else Real.exp (-2 * J e)

theorem fkBondWeight_nonneg (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (ω : E → Bool) :
    0 ≤ fkBondWeight J ω := by
  unfold fkBondWeight
  apply Finset.prod_nonneg
  intro e _
  split
  · rw [sub_nonneg, ← Real.exp_zero, Real.exp_le_exp]
    linarith [hJ e]
  · positivity

/-- The joint unnormalized Edwards–Sokal weight of bonds and spin colors. -/
def fkJointWeight (src dst : E → V) (J : E → ℝ) (ω : E → Bool) (s : V → Bool) : ℝ := by
  classical
  exact if fkColorCompatible src dst ω s then fkBondWeight J ω else 0

/-- Spin weights on the same finite graph, with `true` representing plus. -/
def fkSpinWeight (src dst : E → V) (J : E → ℝ) (s : V → Bool) : ℝ :=
  ∏ e, Real.exp (J e * spin (s (src e)) * spin (s (dst e)))

/-- In free boundary the bond marginal is exactly the (q=2) cluster
weight times the product edge weight, with no pin identifications. -/
theorem fkFreeBondWeight_eq_two_pow_clusters (src dst : E → V) (J : E → ℝ)
    (ω : E → Bool) :
    ∑ s : V → Bool, fkJointWeight src dst J ω s =
      (2 : ℝ) ^ Fintype.card (Quotient (fkClusterSetoid src dst ω)) * fkBondWeight J ω := by
  classical
  unfold fkJointWeight
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard :
      ((Finset.univ : Finset (V → Bool)).filter (fkColorCompatible src dst ω)).card =
        2 ^ Fintype.card (Quotient (fkClusterSetoid src dst ω)) := by
    calc
      _ = Fintype.card {s : V → Bool // fkColorCompatible src dst ω s} :=
        (Fintype.card_of_subtype _ (by simp)).symm
      _ = _ := by
        rw [Fintype.card_congr (fkClusterColorEquiv src dst ω),
          Fintype.card_fun, Fintype.card_bool]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]

omit [Fintype V] in
private theorem fkJointWeight_product (src dst : E → V) (J : E → ℝ)
    (ω : E → Bool) (s : V → Bool) :
    fkJointWeight src dst J ω s =
      ∏ e, if ω e then
        (if s (src e) = s (dst e) then 1 - Real.exp (-2 * J e) else 0)
        else Real.exp (-2 * J e) := by
  classical
  unfold fkJointWeight
  by_cases h : fkColorCompatible src dst ω s
  · rw [ite_eq_left h, fkBondWeight]
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : ω e = true
    · simp [he, h e he]
    · simp [he]
  · rw [ite_eq_right h]
    symm
    unfold fkColorCompatible at h
    push Not at h
    obtain ⟨e, he, he'⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [he, he']

private theorem fk_edge_spin_eq (J : ℝ) (a b : Bool) :
    Real.exp (J * spin a * spin b) =
      Real.exp J * (Real.exp (-2 * J) +
        (if a = b then 1 - Real.exp (-2 * J) else 0)) := by
  cases a <;> cases b <;>
    norm_num [spin, ← Real.exp_add] <;> ring_nf

omit [Fintype V] in
/-- Summing every bond assignment gives exactly the finite Ising spin
Boltzmann weight after multiplication by the common bond normalizer. -/
theorem fkSpinWeight_eq_sum_fkJointWeight (src dst : E → V) (J : E → ℝ) (s : V → Bool) :
    fkSpinWeight src dst J s =
      (∏ e, Real.exp (J e)) * ∑ ω : E → Bool, fkJointWeight src dst J ω s := by
  classical
  simp only [fkSpinWeight, fkJointWeight_product]
  have hs :
      (∑ ω : E → Bool, ∏ e, if ω e then
        (if s (src e) = s (dst e) then 1 - Real.exp (-2 * J e) else 0)
        else Real.exp (-2 * J e)) =
      ∏ e, (Real.exp (-2 * J e) +
        (if s (src e) = s (dst e) then 1 - Real.exp (-2 * J e) else 0)) := by
    let f : E → Bool → ℝ := fun e o => if o then
      (if s (src e) = s (dst e) then 1 - Real.exp (-2 * J e) else 0)
      else Real.exp (-2 * J e)
    change (∑ ω : E → Bool, ∏ e, f e (ω e)) = _
    rw [show (∑ ω : E → Bool, ∏ e, f e (ω e)) =
      ∏ e, ∑ o : Bool, f e o by
        simpa only [Fintype.piFinset_univ] using
          (Finset.sum_prod_piFinset (Finset.univ : Finset Bool) f)]
    simp [f, add_comm]
  rw [hs, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun e _ => fk_edge_spin_eq _ _ _)

/-- Bottom pins take value `b`; top pins take plus. A vertex can belong to
both sets, in which case opposite pins are incompatible. -/
def fkPins (lo hi : Finset V) (b : Bool) (s : V → Bool) : Prop :=
  (∀ x ∈ lo, s x = b) ∧ (∀ x ∈ hi, s x = true)

/-- Absence of an intrinsic end-to-end connection, before wiring either end. -/
def fkNoPinConnection (src dst : E → V) (lo hi : Finset V) (ω : E → Bool) : Prop :=
  ∀ x ∈ lo, ∀ y ∈ hi, ¬ fkIntrinsicConnected src dst ω x y

private def fkReached (src dst : E → V) (lo : Finset V) (ω : E → Bool) (x : V) : Prop :=
  ∃ u ∈ lo, fkIntrinsicConnected src dst ω u x

private def fkFlipLo (src dst : E → V) (lo : Finset V) (ω : E → Bool) (s : V → Bool) :
    V → Bool := by
  classical
  exact fun x => if fkReached src dst lo ω x then !s x else s x

omit [Fintype V] [Fintype E] in
private theorem fkFlipLo_involutive (src dst : E → V) (lo : Finset V) (ω : E → Bool) :
    Function.Involutive (fkFlipLo src dst lo ω) := by
  classical
  intro s
  funext x
  by_cases h : fkReached src dst lo ω x <;> simp [fkFlipLo, h]

omit [Fintype V] [Fintype E] in
private theorem fkFlipLo_compatible {src dst : E → V} {lo : Finset V} {ω : E → Bool}
    {s : V → Bool} (hs : fkColorCompatible src dst ω s) :
    fkColorCompatible src dst ω (fkFlipLo src dst lo ω s) := by
  classical
  intro e he
  have h : fkIntrinsicConnected src dst ω (src e) (dst e) :=
    Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩
  have hh : fkReached src dst lo ω (src e) ↔ fkReached src dst lo ω (dst e) := by
    constructor
    · rintro ⟨x, hx, hxx⟩
      exact ⟨x, hx, Relation.EqvGen.trans _ _ _ hxx h⟩
    · rintro ⟨x, hx, hxx⟩
      exact ⟨x, hx, Relation.EqvGen.trans _ _ _ hxx (Relation.EqvGen.symm _ _ h)⟩
  by_cases hx : fkReached src dst lo ω (src e)
  · simp [fkFlipLo, hx, hh.mp hx, hs e he]
  · have hy : ¬ fkReached src dst lo ω (dst e) := fun h' => hx (hh.mpr h')
    simp [fkFlipLo, hx, hy, hs e he]

omit [Fintype V] [Fintype E] in
private theorem fkFlipLo_pins {src dst : E → V} {lo hi : Finset V} {ω : E → Bool}
    {b : Bool} {s : V → Bool} (hno : fkNoPinConnection src dst lo hi ω)
    (hp : fkPins lo hi b s) :
    fkPins lo hi (!b) (fkFlipLo src dst lo ω s) := by
  classical
  constructor
  · intro x hx
    have hr : fkReached src dst lo ω x := ⟨x, hx, Relation.EqvGen.refl _⟩
    simp [fkFlipLo, hr, hp.1 x hx]
  · intro x hx
    have hr : ¬ fkReached src dst lo ω x := by
      rintro ⟨u, hu, hux⟩
      exact hno u hu x hx hux
    simp [fkFlipLo, hr, hp.2 x hx]

/-- Bond marginal with pinned spins. It counts precisely the compatible
spin colorings, with the same product bond weight for each coloring. -/
def fkPinnedBondWeight (src dst : E → V) (lo hi : Finset V)
    (J : E → ℝ) (b : Bool) (ω : E → Bool) : ℝ := by
  classical
  exact ∑ s : V → Bool, if fkPins lo hi b s then fkJointWeight src dst J ω s else 0

/-- Pointwise Edwards–Sokal two-end identity: opposite pin colors weight exactly
those all-plus bond configurations without a physical connecting cluster. -/
theorem fkPinnedBondWeight_opposite_eq_noConnection (src dst : E → V)
    (lo hi : Finset V) (J : E → ℝ) (ω : E → Bool) :
    fkPinnedBondWeight src dst lo hi J false ω =
      if fkNoPinConnection src dst lo hi ω then fkPinnedBondWeight src dst lo hi J true ω else 0 := by
  classical
  by_cases h : fkNoPinConnection src dst lo hi ω
  · rw [ite_eq_left h]
    let e : (V → Bool) ≃ (V → Bool) :=
      (fkFlipLo_involutive src dst lo ω).toPerm
    have hinv (s : V → Bool) : fkFlipLo src dst lo ω (e s) = s :=
      fkFlipLo_involutive src dst lo ω s
    unfold fkPinnedBondWeight
    apply Fintype.sum_equiv e
    intro s
    have hcompat :
        fkColorCompatible src dst ω s ↔ fkColorCompatible src dst ω (e s) := by
      constructor
      · exact fkFlipLo_compatible
      · intro ht
        have h' : fkColorCompatible src dst ω (fkFlipLo src dst lo ω (e s)) :=
          fkFlipLo_compatible ht
        rwa [hinv] at h' 
    have hpins : fkPins lo hi false s ↔ fkPins lo hi true (e s) := by
      constructor
      · exact fkFlipLo_pins h
      · intro ht
        have h' : fkPins lo hi false (fkFlipLo src dst lo ω (e s)) :=
          fkFlipLo_pins h ht
        rwa [hinv] at h' 
    simp only [hpins, fkJointWeight, hcompat]
  · rw [ite_eq_right h]
    unfold fkPinnedBondWeight
    apply Finset.sum_eq_zero
    intro s _
    by_cases hp : fkPins lo hi false s
    · rw [ite_eq_left hp, fkJointWeight, ite_eq_right]
      intro hc
      apply h
      intro x hx y hy hxy
      have he := fkIntrinsicConnected_color_eq hc hxy
      rw [hp.1 x hx, hp.2 y hy] at he
      exact Bool.false_ne_true he
    · simp [hp]

/-- Normalized finite FK expression for the opposite-to-matching pinned
partition ratio. The denominator is stated explicitly; positivity from
ferromagnetic finite couplings is proved in the specialization below. -/
theorem fkPinnedPartition_ratio (src dst : E → V) (lo hi : Finset V) (J : E → ℝ) :
    (∑ ω : E → Bool, fkPinnedBondWeight src dst lo hi J false ω) /
      (∑ ω : E → Bool, fkPinnedBondWeight src dst lo hi J true ω) =
    (∑ ω : E → Bool, if fkNoPinConnection src dst lo hi ω
      then fkPinnedBondWeight src dst lo hi J true ω else 0) /
      (∑ ω : E → Bool, fkPinnedBondWeight src dst lo hi J true ω) := by
  classical
  congr 1
  exact Finset.sum_congr rfl
    (fun ω _ => fkPinnedBondWeight_opposite_eq_noConnection src dst lo hi J ω)


/-- Ising partition function with fixed bottom and top rows, counting each
spin configuration on the dynamical vertices once. -/
def fkPinnedSpinPartition (src dst : E → V) (lo hi : Finset V)
    (J : E → ℝ) (b : Bool) : ℝ :=
  ∑ s : V → Bool, if fkPins lo hi b s then fkSpinWeight src dst J s else 0

theorem fkPinnedSpinPartition_eq_bond_sum (src dst : E → V) (lo hi : Finset V)
    (J : E → ℝ) (b : Bool) :
    fkPinnedSpinPartition src dst lo hi J b =
      (∏ e, Real.exp (J e)) * ∑ ω : E → Bool, fkPinnedBondWeight src dst lo hi J b ω := by
  classical
  simp only [fkPinnedSpinPartition, fkPinnedBondWeight, fkSpinWeight_eq_sum_fkJointWeight,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : fkPins lo hi b s <;> simp [hs]

/-- All-plus normalized probability of no intrinsic pin-to-pin connection.
The denominator is the same finite bond-and-color normalization as in
the joint model. -/
def fkNoPinConnectionProbability (src dst : E → V) (lo hi : Finset V)
    (J : E → ℝ) : ℝ :=
  (∑ ω : E → Bool, if fkNoPinConnection src dst lo hi ω
      then fkPinnedBondWeight src dst lo hi J true ω else 0) /
    (∑ ω : E → Bool, fkPinnedBondWeight src dst lo hi J true ω)

/-- The ratio of the actual finite spin partition functions equals the
finite all-plus probability of absence of intrinsic pin-to-pin crossing. -/
theorem fkPinnedSpinPartition_ratio_eq_noConnection (src dst : E → V) (lo hi : Finset V)
    (J : E → ℝ) :
    fkPinnedSpinPartition src dst lo hi J false /
      fkPinnedSpinPartition src dst lo hi J true =
    fkNoPinConnectionProbability src dst lo hi J := by
  simp only [fkPinnedSpinPartition_eq_bond_sum, fkNoPinConnectionProbability]
  rw [mul_div_mul_left _ _ (Finset.prod_pos (fun e _ => Real.exp_pos (J e))).ne']
  exact fkPinnedPartition_ratio src dst lo hi J

/-- All plus pins give a positive partition function for finite couplings. -/
theorem fkPinnedSpinPartition_plus_pos (src dst : E → V) (lo hi : Finset V)
    (J : E → ℝ) : 0 < fkPinnedSpinPartition src dst lo hi J true := by
  classical
  unfold fkPinnedSpinPartition
  let s₀ : V → Bool := fun _ => true
  have hs₀ : fkPins lo hi true s₀ := by simp [fkPins, s₀]
  have hpos : 0 < (if fkPins lo hi true s₀ then fkSpinWeight src dst J s₀ else 0) := by
    rw [ite_eq_left hs₀, fkSpinWeight]
    exact Finset.prod_pos (fun _ _ => Real.exp_pos _)
  apply hpos.trans_le
  apply Finset.single_le_sum
    (f := fun s : V → Bool => if fkPins lo hi true s then fkSpinWeight src dst J s else 0)
    (a := s₀) _ (Finset.mem_univ s₀)
  intro s _
  split
  · exact Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
  · exact le_rfl

/-- Normalized expectation of any measured spin test in the finite joint
law. In particular a time-zero indicator can be used without changing the
product edge normalizer or replacing the actual slice by cluster labels. -/
theorem fkSpinExpectation_eq_joint (src dst : E → V) (J : E → ℝ)
    (F : (V → Bool) → ℝ) :
    (∑ s, F s * fkSpinWeight src dst J s) / (∑ s, fkSpinWeight src dst J s) =
      (∑ s, ∑ ω : E → Bool, F s * fkJointWeight src dst J ω s) /
        (∑ s, ∑ ω : E → Bool, fkJointWeight src dst J ω s) := by
  classical
  simp only [fkSpinWeight_eq_sum_fkJointWeight, ← Finset.mul_sum]
  have h : (∑ s : V → Bool, F s * ((∏ e, Real.exp (J e)) *
      ∑ ω : E → Bool, fkJointWeight src dst J ω s)) =
      (∏ e, Real.exp (J e)) * (∑ s, ∑ ω : E → Bool, F s * fkJointWeight src dst J ω s) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro ω _
    ring
  rw [h, mul_div_mul_left _ _ (Finset.prod_pos (fun e _ => Real.exp_pos (J e))).ne']
  simp only [Finset.mul_sum]

end FiniteFK

/-- A periodic finite Lie–Trotter mesh. The index is shifted by one to allow
a distinguished time zero and to avoid division by an empty mesh. -/
abbrev FKTrotterVertex (L M : ℕ) := Site L × Fin (M + 1)

/-- Spatial bonds appear once per time slice, with an additional temporal
edge from each vertex to its successor, including the closing time edge.
For a two-slice mesh the parallel temporal edges remain distinct. -/
abbrev FKTrotterEdge (L M : ℕ) (b : Boundary) :=
  ({e // e ∈ bonds L b} × Fin (M + 1)) ⊕ (Site L × Fin (M + 1))

theorem fkSpatialEdge_ends {L : ℕ} {b : Boundary}
    (e : {e // e ∈ bonds L b}) :
    ∃ x y : Site L, x ≠ y ∧ e.1 = {x, y} :=
  Finset.card_eq_two.mp (card_bond e.2)

/-- Endpoint orientation is arbitrary and only used to list both endpoints
of each geometric bond, whose unordered representation is unchanged. -/
def fkSpatialEdgePair {L : ℕ} {b : Boundary}
    (e : {e // e ∈ bonds L b}) : Site L × Site L :=
  ((fkSpatialEdge_ends e).choose, (fkSpatialEdge_ends e).choose_spec.choose)

theorem fkSpatialEdgePair_unordered {L : ℕ} {b : Boundary}
    (e : {e // e ∈ bonds L b}) : e.1 = {(fkSpatialEdgePair e).1, (fkSpatialEdgePair e).2} :=
  (fkSpatialEdge_ends e).choose_spec.choose_spec.2

/-- First vertex on a physical Trotter edge. -/
def fkTrotterSrc {L M : ℕ} {b : Boundary} : FKTrotterEdge L M b → FKTrotterVertex L M
  | Sum.inl (e, t) => ((fkSpatialEdgePair e).1, t)
  | Sum.inr v => v

/-- Second vertex on a physical Trotter edge, using periodic imaginary time. -/
def fkTrotterDst {L M : ℕ} {b : Boundary} : FKTrotterEdge L M b → FKTrotterVertex L M
  | Sum.inl (e, t) => ((fkSpatialEdgePair e).2, t)
  | Sum.inr (x, t) => (x, t + 1)

/-- The usual finite Ising temporal coupling on the mesh, for positive
transverse field. The zero-field temporal constraint is a separate limit. -/
def fkTrotterCoupling {L M : ℕ} {b : Boundary} (K g : ℝ) : FKTrotterEdge L M b → ℝ
  | Sum.inl _ => K / ((M + 1 : ℕ) : ℝ)
  | Sum.inr _ => -(Real.log (Real.tanh (g / ((M + 1 : ℕ) : ℝ)))) / 2

private theorem tanh_pos_for_fk {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  have h := Real.exp_lt_exp.mpr (show -x < x by linarith)
  exact div_pos (div_pos (sub_pos.mpr h) (by norm_num)) (Real.cosh_pos _)

/-- Nonnegative physical Ising edge couplings on the genuine finite Trotter
mesh at positive transverse field. -/
theorem fkTrotterCoupling_nonneg {L M : ℕ} {b : Boundary} {K g : ℝ}
    (hK : 0 ≤ K) (hg : 0 < g) (e : FKTrotterEdge L M b) :
    0 ≤ fkTrotterCoupling K g e := by
  cases e with
  | inl a => exact div_nonneg hK (by positivity)
  | inr a =>
    apply div_nonneg _ (by norm_num)
    exact neg_nonneg.mpr (Real.log_nonpos
      (tanh_pos_for_fk (div_pos hg (by positivity))).le (Real.tanh_lt_one _).le)

/-- Temporal edge closure parameter is precisely tanh(g times the mesh
spacing); no replacement by a spatial per-edge normalization is made. -/
theorem fkTrotterTemporalClosure {L M : ℕ} {b : Boundary} {K g : ℝ}
    (hg : 0 < g) (x : FKTrotterVertex L M) :
    Real.exp (-2 * fkTrotterCoupling K g (Sum.inr x : FKTrotterEdge L M b)) =
      Real.tanh (g / ((M + 1 : ℕ) : ℝ)) := by
  unfold fkTrotterCoupling
  rw [show -2 * (-Real.log (Real.tanh (g / ((M + 1 : ℕ) : ℝ))) / 2) =
      Real.log (Real.tanh (g / ((M + 1 : ℕ) : ℝ))) by ring]
  exact Real.exp_log (tanh_pos_for_fk (div_pos hg (by positivity)))

/-- Actual time-zero spin extraction; no spatial spins are identified across
the periodic spatial boundary beyond using sites modulo the period. -/
def fkTrotterSeam {L M : ℕ} (s : FKTrotterVertex L M → Bool) : SpinConfig (Site L) :=
  fun x => s (x, 0)

/-- The finite pinned Trotter spin ratio is exactly the all-plus FK intrinsic
no-connection probability. Take `lo` and `hi` to be the full sets of
frozen end vertices in the finite rectangle including its pin rows. -/
theorem fkTrotterPinnedRatio_eq_noConnection
    (L M : ℕ) (b : Boundary) (K g : ℝ) (lo hi : Finset (FKTrotterVertex L M)) :
    let J : FKTrotterEdge L M b → ℝ := fkTrotterCoupling K g
    fkPinnedSpinPartition fkTrotterSrc fkTrotterDst lo hi J false /
      fkPinnedSpinPartition fkTrotterSrc fkTrotterDst lo hi J true =
    fkNoPinConnectionProbability fkTrotterSrc fkTrotterDst lo hi J :=
  fkPinnedSpinPartition_ratio_eq_noConnection
    (fkTrotterSrc (L := L) (M := M) (b := b)) (fkTrotterDst (L := L) (M := M) (b := b))
    lo hi (fkTrotterCoupling K g)

end TFIMCKG
