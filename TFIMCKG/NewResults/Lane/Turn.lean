module

public import TFIMCKG.NewResults.Lane.Base
public import TFIMCKG.NewResults.Lane.Likely

/-!
# Turning a corner

Appendix J.8.4, pp. 137–138, L5343–5347. A projected meeting with
each earlier passage gives the hypothesis of (J.30). The failure
event is always measured on the original input graph.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open Glue
open scoped Classical

variable {R E : Type} {M : ℕ} (s d : E → R) (H X Y B A Z : Set R)

/-- Every old crossing in H meets every new crossing in B in projection. -/
def Cuts (M : ℕ) : Prop :=
  ∀ (U : GraphFKEdge R E M → Bool) C Q a b u v,
    C ⊆ Prod.fst ⁻¹' H → Q ⊆ Prod.fst ⁻¹' B →
    a.1 ∈ X → b.1 ∈ Y → u.1 ∈ A → v.1 ∈ Z →
    Via (graphFKSrc s) (graphFKDst d) U C a b →
    Via (graphFKSrc s) (graphFKDst d) U Q u v →
    ∃ p ∈ Q, ∃ q ∈ C, p.1 = q.1

variable {s d H X Y B A Z} {n : ℕ} {U : GraphFKEdge R E M → Bool}

private theorem budget (hm : Many s d U B A Z n) (hB : B ⊆ H)
    (hC : Cuts s d H X Y B A Z M) :
    let W := U ⊓ mask s d H M
    Budget (graphFKSrc s) (graphFKDst d) Prod.fst W W
      (Prod.fst ⁻¹' (H ∩ A)) (Prod.fst ⁻¹' (H ∩ X)) (Prod.fst ⁻¹' (H ∩ Y))
      (Prod.fst ⁻¹' H) n := by
  intro W F hF
  obtain ⟨u,v,hu,hv,hp⟩ := hm F hF
  obtain ⟨Q,hQ,huQ,hvQ,hpart⟩ := hp.footprint
  have hi : Q ⊆ Prod.fst ⁻¹' H := fun _ h => hB (hQ h).1
  refine ⟨Q,u,⟨hi,huQ,⟨u,⟨hi huQ,hu⟩,Via.refl (Or.inr rfl)⟩,?_⟩,?_,fun _ h => (hQ h).2⟩
  · intro w hw
    exact (hpart w hw).enlarge Set.Subset.rfl fun _ hs ht h =>
      Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true ⟨hi hs,hi ht⟩⟩
  rintro C ⟨a,ha,b,hb,hc⟩
  have hc' : Via (graphFKSrc s) (graphFKDst d) U (C ∩ (Prod.fst ⁻¹' H)) a b := by
    refine ⟨⟨hc.left,ha.1⟩,⟨hc.right,hb.1⟩,fkIntrinsicConnected_mono ?_ hc.path⟩
    intro e
    refine Bool.le_iff_imp.mpr fun he => ?_
    obtain ⟨hw,h₁⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨h₂,h₃⟩ := Bool.and_eq_true_iff.mp hw
    obtain ⟨hs,hd⟩ := of_decide_eq_true h₁
    obtain ⟨hs',hd'⟩ := mask_internal s d H M e h₃
    exact Bool.and_eq_true_iff.mpr ⟨h₂,decide_eq_true ⟨⟨hs,hs'⟩,⟨hd,hd'⟩⟩⟩
  obtain ⟨p,hp,q,hq,he⟩ := hC U _ Q a b u v Set.inter_subset_right
    (fun _ h => (hQ h).1) ha.2 hb.2 hu hv hc' (hpart v hvQ)
  exact ⟨p,hp,q,hq.1,he⟩

theorem turnFailure (hB : B ⊆ H) (hC : Cuts s d H X Y B A Z M)
    (hp : Pass s d U H X Y) (hm : Many s d U B A Z n) (hf : ¬ Pass s d U H X A) :
    rodGlueFailure s d (mask s d H M) (mask s d H M)
      (Prod.fst ⁻¹' H) (Prod.fst ⁻¹' (H ∩ A)) (Prod.fst ⁻¹' (H ∩ X))
      (Prod.fst ⁻¹' (H ∩ Y)) n U := by
  refine ⟨hp.port,budget hm hB hC,?_⟩
  rintro ⟨x,hx,_,a,ha,hc⟩
  exact hf ⟨x,a,hx.2,ha.2,hx.1,ha.1,hc⟩

variable [Fintype R] [Fintype E] [DecidableEq R] {J : E → ℝ} {K g c e : ℝ}

theorem turn (hJ : 0 ≤ J) (hg : 0 < g)
    (hz : ∀ z, (∑ i with s i = z ∨ d i = z, J i) ≤ 4*K)
    (hn : 1 ≤ n) (hB : B ⊆ H) (hC : Cuts s d H X Y B A Z M)
    (hp : Likely (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun U => Pass s d U H X Y) c)
    (hm : Likely (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun U => Many s d U B A Z n) e) :
    Likely (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun U => Pass s d U H X A) (c + e + 4 * Real.exp (8*K+2*g) / n) := by
  have hj : 0 ≤ graphFKCoupling (V := R) M J g := graphFKCoupling_nonneg _ _ _ hg hJ
  let F (U : GraphFKEdge R E M → Bool) :=
    Pass s d U H X Y ∧ Many s d U B A Z n ∧ ¬ Pass s d U H X A
  have ht : Likely (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (fun U => ¬ F U) (4 * Real.exp (8*K+2*g) / n) := by
    have h := rodGlue_bound s d (mask s d H M) (mask s d H M) (Prod.fst ⁻¹' H)
      (Prod.fst ⁻¹' (H ∩ A)) (Prod.fst ⁻¹' (H ∩ X)) (Prod.fst ⁻¹' (H ∩ Y)) hJ hg hz hn
      le_rfl (fun _ hv _ => decide_eq_true ⟨hv,hv⟩) (mask_internal s d H M)
      (fun _ h => h.1) (fun _ h => h.1)
      (fun _ _ h he => Set.mem_preimage.mpr (he.symm ▸ Set.mem_preimage.mp h))
      (fun _ _ h he => Set.mem_preimage.mpr (he.symm ▸ Set.mem_preimage.mp h))
      (fun _ _ h he => Set.mem_preimage.mpr (he.symm ▸ Set.mem_preimage.mp h))
      F (fun _ h => turnFailure hB hC h.1 h.2.1 h.2.2)
    refine le_trans (le_of_eq ?_) h
    refine congrArg (fkFreeAverage _ _ _) (funext fun U => ?_)
    by_cases he : F U <;> simp [he]
  exact (((hp.and hj hm).and hj ht).mono hj fun U h =>
    by_contra fun h' => h.2 ⟨h.1.1,h.1.2,h'⟩)

end TFIMCKG.Lane
