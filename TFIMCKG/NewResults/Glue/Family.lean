module

public import TFIMCKG.NewResults.Glue.Bound
public import Mathlib.Data.List.Chain

/-!
# Constrained paths and the rod hitting number

Appendix J.7.1, p. 131, L5217–5230. Paths are lists of space-time
vertices linked by individual occupied labels in either orientation.
The first-entry condition concerns an uninterrupted portion. The
minimum hitting set must meet the full paths, including their tails.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Glue
open scoped Classical

section Paths
variable {V R E : Type} {s d : E → V} {π : V → R} {U U' : E → Bool}
  {A H X Y C : Set V} {m : ℕ} {paths : Set (List V)}

/-- On explicit lists use the original labelled edges in either direction. -/
theorem Via.of_chain {p x : V} {l : List V}
    (hc : (p :: l).IsChain (fun a b => ∃ e, Step s d U a b e))
    (hi : ∀ v ∈ p :: l, v ∈ C) (hx : x ∈ p :: l) : Via s d U C p x := by
  induction l generalizing p with
  | nil =>
    obtain rfl := List.mem_singleton.mp hx
    exact Via.refl (hi _ (List.mem_singleton.mpr rfl))
  | cons q l ih =>
    have hp := hi p List.mem_cons_self
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Via.refl hp
    obtain ⟨⟨e,he⟩,ht⟩ := List.isChain_cons_cons.mp hc
    have hq : ∀ v ∈ q :: l, v ∈ C := fun v hv => hi v (List.mem_cons_of_mem _ hv)
    exact (he.via hp (hq _ List.mem_cons_self)).trans (ih ht hq hx)

/-- If a vertex set contains a crossing then an actual crossing list stays inside it. -/
theorem Via.exists_chain {x y : V} (h : Via s d U C x y) :
    ∃ l : List V, (l ++ [y]).IsChain (fun a b => ∃ e, Step s d U a b e) ∧
      (∃ t, l ++ [y] = x :: t) ∧ ∀ v ∈ l ++ [y], v ∈ C := by
  let P (w : V) := ∃ l : List V, (l ++ [w]).IsChain (fun a b => ∃ e, Step s d U a b e) ∧
    (∃ t, l ++ [w] = x :: t) ∧ ∀ v ∈ l ++ [w], v ∈ C
  have hstep (a b e) (he : Step s d U a b e) (hb : b ∈ C) : P a → P b := by
    rintro ⟨l,hl,⟨t,ht⟩,hi⟩
    refine ⟨l ++ [a],?_,⟨t ++ [b],by rw [ht, List.cons_append]⟩,?_⟩
    · rw [List.append_assoc]
      exact List.isChain_split.mpr ⟨hl,List.isChain_pair.mpr ⟨e,he⟩⟩
    intro v hv
    rcases List.mem_append.mp hv with h' | h'
    · exact hi _ h'
    exact List.mem_singleton.mp h' ▸ hb
  have hc : fkColorCompatible s d (orderedAnnulusRegionMask s d C U) (fun w => decide (P w)) := by
    intro e he
    obtain ⟨hu,hi⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨hs,hd⟩ := of_decide_eq_true hi
    have h₀ : Step s d U (s e) (d e) e := ⟨hu,Or.inl ⟨rfl,rfl⟩⟩
    exact decide_eq_decide.mpr ⟨hstep _ _ e h₀ hd,hstep _ _ e h₀.symm hs⟩
  have hx : P x := ⟨[],.singleton _,⟨[],rfl⟩,by simpa only [List.nil_append,
    List.mem_singleton,forall_eq] using h.left⟩
  exact of_decide_eq_true ((fkIntrinsicConnected_color_eq hc h.path).symm.trans
    (decide_eq_true hx))

/-- Least number of rods meeting every full path. For a constrained family
on finitely many rods a minimum is attained, even if the family is empty. -/
def rodHitting (π : V → R) (paths : Set (List V)) : ℕ :=
  sInf {n | ∃ F : Finset R, F.card = n ∧ ∀ l ∈ paths, ∃ x ∈ l, π x ∈ F}

/-- Whole path, first entry, uninterrupted portion, optional suffix, and contact
with every explicit crossing. No family closure or independence is assumed. -/
def Constrained (s d : E → V) (π : V → R) (U U' : E → Bool)
    (A X Y H : Set V) (paths : Set (List V)) : Prop :=
  ∀ l ∈ paths, l.IsChain (fun a b => ∃ e, Step s d U' a b e) ∧
    ∃ (pre : List V) (x : V) (part post : List V),
      l = pre ++ (x :: part) ++ post ∧
      (∃ p ∈ A, ∃ t, pre ++ [x] = p :: t) ∧ (∀ v ∈ pre, v ∉ H) ∧
      (∀ v ∈ x :: part, v ∈ H) ∧ (x :: part).IsChain (fun a b => ∃ e, Step s d U a b e) ∧
      ∀ u ∈ X, ∀ v ∈ Y, ∀ r t : List V, r ++ [v] = u :: t →
        (r ++ [v]).IsChain (fun a b => ∃ e, Step s d U a b e) →
        ∃ q ∈ x :: part, ∃ w ∈ r ++ [v], π q = π w

@[simp] theorem rodHitting_empty (π : V → R) : rodHitting π ∅ = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅,rfl,fun _ h => False.elim h⟩)

/-- Every admissible list contains its first entry in the smaller domain.
Consequently all rods together give a finite hitting set. -/
theorem Constrained.rodHitting_attained [Fintype R]
    (hv : Constrained s d π U U' A X Y H paths) :
    ∃ F : Finset R, F.card = rodHitting π paths ∧ ∀ l ∈ paths, ∃ x ∈ l, π x ∈ F := by
  unfold rodHitting
  refine Nat.sInf_mem (s := {n | ∃ F : Finset R, F.card = n ∧
    ∀ l ∈ paths, ∃ x ∈ l, π x ∈ F}) ⟨_,Finset.univ,rfl,?_⟩
  intro l hl
  obtain ⟨_,pre,x,part,post,rfl,_⟩ := hv l hl
  exact ⟨x,List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
    Finset.mem_univ _⟩

/-- A set smaller than the hitting number misses an entire path. -/
theorem rodHitting_avoids (hτ : m ≤ rodHitting π paths) (F : Finset R) (hF : F.card < m) :
    ∃ l ∈ paths, ∀ x ∈ l, π x ∉ F := by
  have hn : ¬ ∀ l ∈ paths, ∃ v ∈ l, π v ∈ F :=
    fun h => hF.not_ge (hτ.trans (Nat.sInf_le ⟨F,rfl,h⟩))
  push Not at hn
  exact hn

theorem Constrained.le_rodHitting_iff [Fintype R]
    (hv : Constrained s d π U U' A X Y H paths) :
    m ≤ rodHitting π paths ↔ ∀ F : Finset R, F.card < m → ∃ l ∈ paths, ∀ x ∈ l, π x ∉ F := by
  refine ⟨rodHitting_avoids,fun h => le_of_not_gt fun hlt => ?_⟩
  obtain ⟨F,he,hh⟩ := hv.rodHitting_attained
  obtain ⟨l,hl,ha⟩ := h F (he.trans_lt hlt)
  obtain ⟨x,hx,hF⟩ := hh l hl
  exact ha x hx hF

/-- The path hypothesis supplies a portion avoiding any forbidden set of fewer than m rods. -/
theorem Constrained.budget (hv : Constrained s d π U U' A X Y H paths)
    (hτ : m ≤ rodHitting π paths) : Budget s d π U U' A X Y H m := by
  intro F hF
  obtain ⟨l,hl,havoid⟩ := rodHitting_avoids hτ F hF
  obtain ⟨hc,pre,x,part,post,rfl,⟨p,hp,t,ht⟩,hpre,hi,hpart,htouch⟩ := hv l hl
  have hlead := (List.isChain_split.mp hc.left_of_append).1
  have hx : x ∈ pre ++ [x] := List.mem_append_right _ List.mem_cons_self
  have hd : ∀ v ∈ pre ++ [x], v ∈ Hᶜ ∪ {x} := by
    intro v h
    exact (List.mem_append.mp h).imp (hpre v) List.mem_singleton.mp
  rw [ht] at hlead hx hd
  let Q := {v | v ∈ x :: part}
  refine ⟨Q,x,⟨fun v h => hi v h,List.mem_cons_self,⟨p,hp,Via.of_chain hlead hd hx⟩,
    fun _ h => Via.of_chain hpart (fun _ h => h) h⟩,?_,?_⟩
  · rintro C ⟨u,hu,v,hv,h⟩
    obtain ⟨r,hr,⟨t,ht⟩,hin⟩ := h.exists_chain
    obtain ⟨q,hq,w,hw,he⟩ := htouch u hu v hv r t ht hr
    exact ⟨q,hq,w,hin w hw,he⟩
  exact fun q h => havoid q (List.mem_append_left _ (List.mem_append_right _ h))

/-- Connection to any crossing vertex is precisely the endpoint test in Joined. -/
theorem Joined.iff_crossing_vertex (hle : U ≤ U') : Joined s d U U' A X Y ↔
    ∃ x ∈ X, ∃ y ∈ Y, ∃ w, fkIntrinsicConnected s d U x w ∧
      fkIntrinsicConnected s d U w y ∧ reachesPort s d A U' w := by
  constructor
  · rintro ⟨x,hx,⟨y,hy,hc⟩,ha⟩
    exact ⟨x,hx,y,hy,x,.refl _,hc.connected,ha⟩
  rintro ⟨x,hx,y,hy,w,hxw,hwy,ha⟩
  exact ⟨x,hx,⟨y,hy,Via.univ_iff.mpr (.trans _ _ _ hxw hwy)⟩,
    ha.pre (fkIntrinsicConnected_mono hle hxw)⟩

/-- When both graphs agree the whole path may serve as the portion. -/
theorem Constrained.whole
    (h : ∀ l ∈ paths, l.IsChain (fun a b => ∃ e, Step s d U a b e) ∧
      (∃ p ∈ A, ∃ t, l = p :: t) ∧ (∀ v ∈ l, v ∈ H) ∧
      ∀ u ∈ X, ∀ v ∈ Y, ∀ r t : List V, r ++ [v] = u :: t →
        (r ++ [v]).IsChain (fun a b => ∃ e, Step s d U a b e) →
        ∃ q ∈ l, ∃ w ∈ r ++ [v], π q = π w) :
    Constrained s d π U U A X Y H paths := by
  intro l hl
  obtain ⟨hc,⟨p,hp,t,rfl⟩,hi,ht⟩ := h l hl
  exact ⟨hc,[],p,t,[],by simp,⟨p,hp,[],rfl⟩,by simp,hi,hc,ht⟩

end Paths

variable {R E : Type} {M : ℕ} (s d : E → R) (D D' : GraphFKEdge R E M → Bool)
  (H A X Y : Set (GraphFKVertex R M))
  (paths : (GraphFKEdge R E M → Bool) → Set (List (GraphFKVertex R M)))

/-- The event on the left of (J.30). Both masks and the family use the same graph. -/
def familyFailure (m : ℕ) (U : GraphFKEdge R E M → Bool) : Prop :=
  PortConnection (graphFKSrc s) (graphFKDst d) X Y (U ⊓ D) ∧
  m ≤ rodHitting Prod.fst (paths U) ∧
  ¬ Joined (graphFKSrc s) (graphFKDst d) (U ⊓ D) (U ⊓ D') A X Y

theorem familyFailure.to_rodGlueFailure {s d : E → R} {D D' U : GraphFKEdge R E M → Bool}
    {H A X Y : Set (GraphFKVertex R M)} {m : ℕ}
    {paths : (GraphFKEdge R E M → Bool) → Set (List (GraphFKVertex R M))}
    (h : familyFailure s d D D' A X Y paths m U)
    (hv : Constrained (graphFKSrc s) (graphFKDst d) Prod.fst
      (U ⊓ D) (U ⊓ D') A X Y H (paths U)) :
    rodGlueFailure s d D D' H A X Y m U :=
  ⟨h.1,hv.budget h.2.1,h.2.2⟩

variable [Fintype R] [Fintype E] [DecidableEq R] {J : E → ℝ} {K g : ℝ} {m : ℕ}

/-- Equation (J.30) for arbitrary further path constraints on a single FK configuration. -/
theorem rodGlue_family (hJ : 0 ≤ J) (hg : 0 < g)
    (hz : ∀ z, (∑ e with s e = z ∨ d e = z, J e) ≤ 4*K)
    (hm : 1 ≤ m) (hd : D ≤ D')
    (hvert : ∀ v ∈ H, ∀ t, D (.inr (v.1,t)) = true)
    (hint : Internal (graphFKSrc s) (graphFKDst d) D H)
    (hx : X ⊆ H) (hy : Y ⊆ H)
    (ha : Rods Prod.fst A) (hr : Rods Prod.fst X) (ht : Rods Prod.fst Y)
    (hv : ∀ U, Constrained (graphFKSrc s) (graphFKDst d) Prod.fst
      (U ⊓ D) (U ⊓ D') A X Y H (paths U)) :
    fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun U => if familyFailure s d D D' A X Y paths m U then 1 else 0) ≤
        32 * Real.exp (8*K+2*g) / m :=
  (rodGlue_bound s d D D' H A X Y hJ hg hz hm hd hvert hint hx hy ha hr ht _
    (fun U h => h.to_rodGlueFailure (hv U))).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le) (Nat.cast_nonneg _))

/-- The square-lattice specialization with constant spatial coupling and degree at most four. -/
theorem rodGlue_family_uniform (hK : 0 ≤ K) (hg : 0 < g)
    (hdeg : ∀ z, (Finset.univ.filter (fun e => s e = z ∨ d e = z)).card ≤ 4)
    (hm : 1 ≤ m) (hd : D ≤ D')
    (hvert : ∀ v ∈ H, ∀ t, D (.inr (v.1,t)) = true)
    (hint : Internal (graphFKSrc s) (graphFKDst d) D H)
    (hx : X ⊆ H) (hy : Y ⊆ H)
    (ha : Rods Prod.fst A) (hr : Rods Prod.fst X) (ht : Rods Prod.fst Y)
    (hv : ∀ U, Constrained (graphFKSrc s) (graphFKDst d) Prod.fst
      (U ⊓ D) (U ⊓ D') A X Y H (paths U)) :
    fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _ => K) g)
      (fun U => if familyFailure s d D D' A X Y paths m U then 1 else 0) ≤
        32 * Real.exp (8*K+2*g) / m := by
  refine rodGlue_family s d D D' H A X Y paths (fun _ => hK) hg ?_ hm hd hvert
    hint hx hy ha hr ht hv
  intro z
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg z) hK

end TFIMCKG.Glue
