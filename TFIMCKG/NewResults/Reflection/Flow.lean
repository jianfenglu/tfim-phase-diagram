module

public import TFIMCKG.NewResults.Reflection.Walk

/-!
# Intersection and rank for actual projected walks

Appendix J.3.2, L4986–4990. Count each signed traversal, including
repeated steps and reversals. The gradient identity telescopes from
the starting vertex to the endpoint. Only bonds actually in the
projection can carry a nonzero signed count.
-/

public noncomputable section
namespace TFIMCKG
open SpatialGrid
open scoped Classical

variable {w h M : ℕ} {P Q : CylinderShape w h M}
  {x y : CylinderVertex w h} {a b c d : ℤ}

theorem TraceWalk.flow (p : TraceWalk P x y a b) :
    ∃ A B : CylinderVertex w h → ℤ,
      (∀ r, A r ≠ 0 → usesRowBond P r) ∧ (∀ r, B r ≠ 0 → usesColumnBond P r) ∧
      (∑ r, A r) = a ∧ (∑ r, B r) = b ∧
      ∀ f, (rectangle w h).flowTest A B f = f y - f x := by
  induction p with
  | east x he =>
    refine ⟨fun r => if r = x then 1 else 0,fun _ => 0,?_,by simp,by simp,by simp,?_⟩
    · intro r hr
      by_cases h : r = x
      · exact h.symm ▸ he
      simp [h] at hr
    · intro f
      simp [flowTest,ite_mul]
  | north x he =>
    refine ⟨fun _ => 0,fun r => if r = x then 1 else 0,by simp,?_,by simp,by simp,?_⟩
    · intro r hr
      by_cases h : r = x
      · exact h.symm ▸ he
      simp [h] at hr
    · intro f
      simp [flowTest,ite_mul]
  | nil x => exact ⟨fun _ => 0,fun _ => 0,by simp [flowTest]⟩
  | rev p ih =>
    obtain ⟨A,B,hA,hB,rfl,rfl,hf⟩ := ih
    refine ⟨-A,-B,fun r hn => hA r (by simpa using hn),fun r hn => hB r (by simpa using hn),
      by simp,by simp,fun f => ?_⟩
    rw [← neg_sub,← hf]
    simp only [flowTest,Pi.neg_apply,neg_mul,← neg_add,Finset.sum_neg_distrib]
  | append p q ih ij =>
    obtain ⟨A,B,hA,hB,rfl,rfl,hf⟩ := ih
    obtain ⟨C,D,hC,hD,rfl,rfl,hg⟩ := ij
    refine ⟨A+C,B+D,?_,?_,by simp [Finset.sum_add_distrib],by simp [Finset.sum_add_distrib],
      fun f => ?_⟩
    · intro r hr
      by_contra hn
      simp [not_not.mp (mt (hA r) hn),not_not.mp (mt (hC r) hn)] at hr
    · intro r hr
      by_contra hn
      simp [not_not.mp (mt (hB r) hn),not_not.mp (mt (hD r) hn)] at hr
    · specialize hf f
      specialize hg f
      simp only [flowTest,Pi.add_apply,add_mul,Finset.sum_add_distrib] at hf hg ⊢
      linarith only [hf,hg]

variable [NeZero w] [NeZero h]

theorem traceDisplacement.parallel (hp : traceDisplacement P a b)
    (hq : traceDisplacement Q c d) (hm : ¬ traceContact P Q) : a*d = b*c := by
  obtain ⟨_,p⟩ := hp
  obtain ⟨_,q⟩ := hq
  obtain ⟨A,B,hA,hB,rfl,rfl,hf⟩ := p.flow
  obtain ⟨C,D,hC,hD,rfl,rfl,hg⟩ := q.flow
  have ha : (rectangle w h).ClosedFlow A B := fun f => (hf f).trans (sub_self _)
  have hc : (rectangle w h).ClosedFlow C D := fun f => (hg f).trans (sub_self _)
  refine ha.parallel hc ?_ ?_
  · intro r
    by_contra! hn
    exact hm ⟨_,(hA _ hn.1).visits.2,(hD _ hn.2).visits.1⟩
  · intro r
    by_contra! hn
    exact hm ⟨_,(hB _ hn.1).visits.2,(hC _ hn.2).visits.1⟩

theorem traceDisplacement.hub (hp : traceDisplacement P a b)
    (hq : traceDisplacement Q c d) (hne : a*d ≠ b*c) : traceHub P Q := by
  exact ⟨by_contra fun hm => hne (hp.parallel hq hm),
    a,b,c,d,hp.mono le_sup_left,hq.mono le_sup_right,hne⟩

theorem FullTraceRank.contact (hp : FullTraceRank P)
    (hq : traceDisplacement Q c d) (hd : d ≠ 0) : traceContact P Q := by
  by_contra hm
  obtain ⟨a,b,a',b',ha,hb,hn⟩ := hp
  have he := ha.parallel hq hm
  have he' := hb.parallel hq hm
  apply hn
  apply mul_right_cancel₀ hd
  calc
    _ = b' * (a*d) := by ring
    _ = b * (a'*d) := by rw [he,he'];ring
    _ = _ := by ring

theorem traceHub.touches (hp : traceHub P Q) {T : CylinderShape w h M}
    (ht : traceDisplacement T c d) (hd : d ≠ 0) : traceContact P T ∨ traceContact Q T := by
  obtain ⟨x,⟨t,e,he,hs⟩,hx⟩ := hp.2.contact ht hd
  change (P e || Q e) = true at he
  rw [Bool.or_eq_true] at he
  rcases he with he | he
  · exact .inl ⟨x,⟨t,e,he,hs⟩,hx⟩
  · exact .inr ⟨x,⟨t,e,he,hs⟩,hx⟩

theorem ZeroHorizontalWinding.of_miss (hz : ZeroHorizontalWinding P)
    (hp : traceDisplacement P a b) (hb : b ≠ 0) (hm : ¬ traceContact P Q) :
    ZeroHorizontalWinding Q := by
  obtain ⟨x,p⟩ := hp
  intro y m q
  obtain ⟨n,r⟩ := q.trace
  have hp' : traceDisplacement P a b := ⟨x,p⟩
  have he := hp'.parallel (show traceDisplacement Q m n from ⟨y,r⟩) hm
  rw [hz x a p.projected,zero_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hb

theorem traceHub_of_flip {R : CylinderShape w h M} (hp : traceDisplacement P a b)
    (ha : a ≠ 0) (hq : traceDisplacement Q c d) (hd : d ≠ 0)
    (hr : traceDisplacement R (-c) d) (hm : ¬ traceContact P Q) :
    traceHub P R := by
  refine hp.hub hr ?_
  have he := hp.parallel hq hm
  rw [mul_neg,← he]
  exact fun hn => (mul_ne_zero ha hd) (by omega)

end TFIMCKG
