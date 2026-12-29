module

public import TFIMCKG.Unconditional.Sharpness.Isolation
public import TFIMCKG.OrderedFKAllTrueClusterHit

/-!
Influence through a cut. Two exterior tests will be used: connection
from a fixed exterior point, and the all-plus probability on exterior pins.
-/
@[expose] public noncomputable section

namespace TFIMCKG.Sharpness
open scoped Classical
open Finset
variable {V E : Type} {s d : E → V} {H : Finset E} {R : Set V}

theorem conn_off (cut : ∀ e ∉ H, s e ∈ R ↔ d e ∈ R)
    {a b : E → Bool} (ha : orderedFKAllValue H false a)
    (heq : ∀ e, s e ∉ R → a e = b e)
    {x y : V} (h : fkIntrinsicConnected s d a x y) :
    (x ∈ R ↔ y ∈ R) ∧ (x ∉ R → fkIntrinsicConnected s d b x y) := by
  induction h with
  | rel u v h =>
    obtain ⟨e,ho,rfl,rfl⟩ := h
    have he : e ∉ H := fun he => Bool.false_ne_true ((ha e he).symm.trans ho)
    exact ⟨cut e he,fun hx => .rel _ _ ⟨e,(heq e hx).symm.trans ho,rfl,rfl⟩⟩
  | refl => exact ⟨Iff.rfl,fun _ => .refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,fun h => .symm _ _ (ih.2 (ih.1.not.mpr h))⟩
  | trans _ _ _ _ _ i j =>
    exact ⟨i.1.trans j.1,fun h => .trans _ _ _ (i.2 h) (j.2 (i.1.not.mp h))⟩

theorem conn_splice (cut : ∀ e ∉ H, s e ∈ R ↔ d e ∈ R)
    {a b : E → Bool} (ha : orderedFKAllValue H false a) (hb : orderedFKAllValue H false b)
    {x : V} (hx : x ∉ R) (y : V) :
    fkIntrinsicConnected s d ((s ⁻¹' R).piecewise a b) x y ↔ fkIntrinsicConnected s d b x y := by
  have eq (e : E) (he : s e ∉ R) : (s ⁻¹' R).piecewise a b e = b e :=
    Set.piecewise_eq_of_notMem _ _ _ he
  exact ⟨fun h => (conn_off cut (splice_closed _ ha hb) eq h).2 hx,
    fun h => (conn_off cut hb (fun e he => (eq e he).symm) h).2 hx⟩

private theorem hit_card_le [Fintype V] {a b : E → Bool} (P : Set V)
    (h : ∀ x ∈ P, ∀ y ∈ P, fkIntrinsicConnected s d a x y → fkIntrinsicConnected s d b x y) :
    Nat.card (OrderedFKHitCluster s d b P) ≤ Nat.card (OrderedFKHitCluster s d a P) := by
  let Q := OrderedFKHitCluster s d a P
  have ex (u : Q) : ∃ x ∈ P, Quotient.mk (fkClusterSetoid s d a) x = u.val := u.property
  choose rep pin eq using ex
  let F : Q → OrderedFKHitCluster s d b P :=
    fun u => ⟨Quotient.mk _ (rep u), rep u,pin u,rfl⟩
  have su : Function.Surjective F := by
    rintro ⟨q,hq⟩
    obtain ⟨x,hx,rfl⟩ := hq
    let u : Q := ⟨Quotient.mk _ x,x,hx,rfl⟩
    exact ⟨u,Subtype.ext (Quotient.sound (h _ (pin u) x hx (Quotient.exact (eq u))))⟩
  let _ : Finite Q := by unfold Q OrderedFKHitCluster; infer_instance
  exact Nat.card_le_card_of_surjective F su

theorem plus_splice [Fintype V] (cut : ∀ e ∉ H, s e ∈ R ↔ d e ∈ R)
    {a b : E → Bool} (ha : orderedFKAllValue H false a) (hb : orderedFKAllValue H false b)
    {P : Set V} (hP : Disjoint P R) :
    orderedFKAllTrueColorProbability s d ((s ⁻¹' R).piecewise a b) P =
      orderedFKAllTrueColorProbability s d b P := by
  unfold orderedFKAllTrueColorProbability
  congr 1
  exact le_antisymm
    (hit_card_le P fun _ hx y _ => (conn_splice cut ha hb (Set.disjoint_left.mp hP hx) y).mpr)
    (hit_card_le P fun _ hx y _ => (conn_splice cut ha hb (Set.disjoint_left.mp hP hx) y).mp)

variable [Fintype V] [Fintype E] (J : E → ℝ) (hJ : ∀ e, 0 < J e)

theorem bonds_mass (S : Finset E) :
    (bonds s d J hJ).mass S ⊥ = orderedFKEventMass s d J (orderedFKAllValue S false) := by
  refine sum_congr rfl fun a _ => ?_
  exact if_congr (closed_eqOn S a) rfl rfl

theorem bonds_mass_ge (S : Finset E) :
    Real.exp (-2 * ∑ e ∈ S, J e) ≤
      (bonds s d J hJ).mass S ⊥ / (bonds s d J hJ).total := by
  rw [le_div_iff₀ (Law.total_pos _),bonds_mass]
  have h := (orderedFKEventMass_allClosed_bounds s d J (fun e => (hJ e).le)
    (fun _ => True) S (fun _ _ _ _ => Iff.rfl)).1
  simpa only [Law.total,bonds,orderedFKEventMass,ite_true,true_and] using h

theorem bonds_mass_le (e : E) :
    (bonds s d J hJ).mass {e} ⊥ / (bonds s d J hJ).total ≤
      1 - orderedFKOpenLower (J e) := by
  rw [div_le_iff₀ (Law.total_pos _),bonds_mass]
  have h := orderedFKEventMass_closed_le s d J (fun i => (hJ i).le)
    (fun _ => True) e (fun _ _ => Iff.rfl)
  simpa only [Law.total,bonds,orderedFKEventMass,ite_true,true_and,orderedFKAllValue,mem_singleton,
    forall_eq] using h

theorem cut_cov_le (cut : ∀ e ∉ H, s e ∈ R ↔ d e ∈ R)
    {i : E} (hi : s i ∈ R) (f : (E → Bool) → ℝ) (hf : 0 ≤ f) (hm : Monotone f)
    (hlocal : ∀ a b, orderedFKAllValue H false a → orderedFKAllValue H false b →
      f ((s ⁻¹' R).piecewise a b) = f b) :
    (bonds s d J hJ).cov f (Law.bit i) ≤
      (1 - orderedFKOpenLower (J i)) * Real.exp (2 * ∑ e ∈ H, J e) *
        ∑ j ∈ H, (bonds s d J hJ).cov f (Law.bit j) := by
  let μ := bonds s d J hJ
  have hsum : 0 ≤ ∑ j ∈ H, μ.cov f (Law.bit j) :=
    sum_nonneg fun j _ => μ.cov_nonneg f _ hf (Law.bit_nonneg j) hm (Law.bit_mono j)
  refine (μ.cov_cut_le f hf hm H i (isolate_cond cut J hJ hi f hlocal)).trans
    (mul_le_mul_of_nonneg_right ?_ hsum)
  rw [← neg_neg (2 * ∑ e ∈ H, J e),Real.exp_neg,← div_eq_mul_inv,← neg_mul]
  exact div_le_div₀ (sub_nonneg.mpr (orderedFKOpenLower_mem_Icc _ (hJ i).le).2)
    (bonds_mass_le J hJ i) (Real.exp_pos _)
    (bonds_mass_ge J hJ H)

end TFIMCKG.Sharpness
