module

public import TFIMCKG.NewResults.Queries.Spatial
public import TFIMCKG.NewResults.Queries.Corners
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Spatial field increments of the finite bridge

A signed field is a sum of one-spin functions with real coefficients.
Allowing constant terms at prescribed sites keeps the description valid
on a clipped edge or alongside a pinned rod. The bound is on the sum of
absolute coefficients, counting all time slices.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L m N : ℕ} {S : Finset (Site L)}

abbrev MeshInterior (S : Finset (Site L)) (m N : ℕ) := ↥S → MeshRod m N

/-- One site at one mesh time, or a constant when that spin is fixed. -/
def MeshSpin (i : Site L) (F : MeshInterior S m N → ℝ) : Prop :=
  (∃ c : ℝ, F = fun _ => c) ∨
  ∃ (hi : i ∈ S) (j : Fin m) (k : Fin N), F = fun x => spin (x ⟨i,hi⟩ j k.succ)

/-- A field supported on the sites satisfying p with total absolute
coefficient at most M. The label set may include repeated sites. -/
def MeshField (p : Site L → Prop) (F : MeshInterior S m N → ℝ) (M : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (X : I → MeshInterior S m N → ℝ) (a : I → ℝ),
    F = (fun x => ∑ i, a i * X i x) ∧
    (∀ i, ∃ y, p y ∧ MeshSpin y (X i)) ∧ (∑ i, |a i|) ≤ M

variable {p : Site L → Prop} {F G : MeshInterior S m N → ℝ} {M M' : ℝ}

theorem MeshField.mono (h : MeshField p F M) (hle : M ≤ M') : MeshField p F M' := by
  obtain ⟨I,inst,X,a,hf,hx,ha⟩ := h
  exact ⟨I,inst,X,a,hf,hx,ha.trans hle⟩

theorem MeshField.single {i : Site L} (hi : p i) (hF : MeshSpin i F) (a : ℝ) :
    MeshField p (fun x => a * F x) |a| :=
  ⟨Unit,inferInstance,fun _ => F,fun _ => a, by simp,
    fun _ => ⟨i,hi,hF⟩, by simp⟩

theorem MeshField.add (hF : MeshField p F M) (hG : MeshField p G M') :
    MeshField p (fun x => F x + G x) (M+M') := by
  obtain ⟨I,instI,X,a,rfl,hx,ha⟩ := hF
  obtain ⟨J,instJ,Y,b,rfl,hy,hb⟩ := hG
  refine ⟨I ⊕ J, inferInstance, Sum.elim X Y, Sum.elim a b, ?_, ?_, ?_⟩
  · funext x
    simp [Fintype.sum_sum_type]
  · rintro (i|j)
    · exact hx i
    exact hy j
  · rw [Fintype.sum_sum_type]
    exact add_le_add ha hb

theorem MeshField.sum {ι : Type} (s : Finset ι) (Z : ι → MeshInterior S m N → ℝ)
    (h : ∀ i ∈ s, MeshField p (Z i) M) :
    MeshField p (fun x => ∑ i ∈ s, Z i x) (s.card*M) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp,fun i => i.elim,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Finset.sum_insert hi]
    rw [add_comm _ M]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem disorderedLawCov_const_left {Ω : Type*} [Fintype Ω] {q : Ω → ℝ}
    (hq : disorderedFiniteLaw q) (c : ℝ) (G : Ω → ℝ) :
    disorderedLawCov q (fun _ => c) G = 0 := by
  have h : disorderedLawMean q (fun _ => c) = c := by
    rw [disorderedLawMean, ← Finset.sum_mul, hq.2, one_mul]
  rw [disorderedLawCov, h]
  simp only [disorderedLawMean, Finset.mul_sum, mul_left_comm c, sub_self]

/-- The componentwise input concerns only actual spins. No estimate for
observables which are fixed constants needs to be assumed. -/
def MeshCovariance (b : Boundary) (c C : ℝ) (w : MeshInterior S m N → ℝ) : Prop :=
  ∀ (A B : MeshInterior S m N → ℝ) (p q : Site L → Prop) (M M' : ℝ),
    MeshField p A M → MeshField q B M' →
    ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ (i j : ↥S)
      (u v : Fin m) (a d : Fin N),
    |disorderedLawCov (tiltedLaw w A B s t)
      (fun x => spin (x i u a.succ)) (fun x => spin (x j v d.succ))| ≤
        C * Real.exp (-c * rodBoxDistance b i.val j.val)

variable {w : MeshInterior S m N → ℝ} {b : Boundary} {c C : ℝ} {q : Site L → Prop}

theorem MeshCovariance.component (h : MeshCovariance b c C w)
    (hw : ∀ x, 0 ≤ w x) (hp : ∃ x, 0 < w x) (hC : 0 ≤ C)
    {A B : MeshInterior S m N → ℝ} (hA : MeshField p A M) (hB : MeshField q B M')
    {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {i j : Site L} (hf : MeshSpin i F) (hg : MeshSpin j G) :
    |disorderedLawCov (tiltedLaw w A B s t) F G| ≤
      C * Real.exp (-c * rodBoxDistance b i j) := by
  have hq := tiltedLaw_finiteLaw A B hw hp s t
  rcases hf with ⟨a,rfl⟩ | ⟨hi,u,l,rfl⟩
  · rw [disorderedLawCov_const_left hq, abs_zero]; positivity
  rcases hg with ⟨a,rfl⟩ | ⟨hj,v,r,rfl⟩
  · rw [disorderedLawCov_comm, disorderedLawCov_const_left hq, abs_zero]; positivity
  exact h A B p q M M' hA hB s hs t ht ⟨i,hi⟩ ⟨j,hj⟩ u v l r

/-- Interpolating separated fields makes the log-partition difference no
larger than the product of the two field budgets and the covariance bound. -/
theorem MeshCovariance.four_corners (h : MeshCovariance b c C w)
    (hw : ∀ x, 0 ≤ w x) (hp : ∃ x, 0 < w x) (hC : 0 ≤ C) (hc : 0 < c)
    (hF : MeshField p F M) (hG : MeshField q G M') {d : ℝ}
    (hd : ∀ i j, p i → q j → d ≤ (rodBoxDistance b i j : ℝ)) :
    |Real.log (tiltedPartition w F G 1 1) - Real.log (tiltedPartition w F G 0 1) -
      (Real.log (tiltedPartition w F G 1 0) - Real.log (tiltedPartition w F G 0 0))| ≤
      M * M' * (C * Real.exp (-c*d)) := by
  obtain ⟨I,instI,X,a,he,hx,ha⟩ := id hF
  obtain ⟨J,instJ,Y,e,hg,hy,he'⟩ := id hG
  subst F G
  have hM : 0 ≤ M := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) ha
  refine (abs_log_tiltedPartition_four_corners_le_of_pairwise X Y a e hw hp
    (c := C * Real.exp (-c*d)) ?_).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul ha he' (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      hM) (by positivity))
  intro s hs t ht i j
  obtain ⟨l,hl,hf⟩ := hx i
  obtain ⟨r,hr,hg⟩ := hy j
  exact (h.component hw hp hC hF hG hs ht hf hg).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hd l r hl hr) (neg_nonpos.mpr hc.le))) hC)

end TFIMCKG
