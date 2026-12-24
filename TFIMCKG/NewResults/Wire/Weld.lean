module

public import TFIMCKG.NewResults.Wire.Ray
public import TFIMCKG.NewResults.Radius.Sparse

/-!
# Joining two hits in the prescribed chart

Appendix J.9.3, p. 140, L5391–5396. If both arms meet full rods
connected to the exterior but the rods are not connected in the
window, there are two distinct escaping components. An exit in
the parity graph is also an exit in the donor support.
-/

public section
namespace TFIMCKG.Wire
open Glue
open scoped Classical

variable {w n M r t a b c d m : ℕ} [NeZero w] [NeZero n] {K g ε : ℝ}
  {z : CylinderVertex w n} {A B : Set (CylinderVertex w n)} {U Q : CylinderShape w n M}

theorem weld_of_meets (hw : 4*d+4 ≤ w) (hn : 4*d+4 ≤ n)
    (ha : Meets z A c d U) (hb : Meets z B c d U) (ht : ¬ event z 2 c d U) :
    Weld z A B U := by
  obtain ⟨x,hx,hx',h₁,hx''⟩ := ha
  obtain ⟨y,hy,hy',h₂,hy''⟩ := hb
  have hc : Via (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U
      (window M z d) (x,0) (y,0) := by
    by_contra h
    apply ht
    refine ⟨![(x,0),(y,0)],?_,?_⟩
    · intro i
      fin_cases i
      · exact ⟨hx',hx''⟩
      exact ⟨hy',hy''⟩
    intro i j hij he
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact h he
    · exact h he.symm
    exact hij rfl
  refine ⟨x,hx,y,hy,?_,fkIntrinsicConnected_mono ?_ hc.path⟩
  · intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact h₁
    exact h₂
  intro e
  refine Bool.le_iff_imp.mpr fun he => Bool.and_eq_true_iff.mpr ?_
  obtain ⟨he,hm⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨hs,hd⟩ := of_decide_eq_true hm
  exact ⟨he,decide_eq_true ⟨(centeredBox_outer z hw hn hs).2.1,
    (centeredBox_outer z hw hn hd).2.1⟩⟩

omit [NeZero w] [NeZero n] in
theorem one_of_exit (h : boxExit z r t Q) (hle : Q ≤ U) (hr : r ≤ c) (hd : d ≤ t) :
    event z 1 c d U := by
  obtain ⟨x,y,hx,hy,hc⟩ := h
  exact ⟨fun _ => x,fun _ => ⟨centeredBox_mono z hr hx,y,
    fun hh => hy (centeredBox_mono z hd hh),fkIntrinsicConnected_mono hle hc⟩,
    fun _ _ hij => (hij (Subsingleton.elim _ _)).elim⟩

theorem failure (hK : 0 < K) (hg : 0 < g) (hw : 4*d+4 ≤ w) (hn : 4*d+4 ≤ n)
    (hr : r ≤ c) (hd : d ≤ t)
    (ha : law (M := M) K g (fun U => event z 1 c d U ∧ ¬ Meets z A c d U) ≤ 2*ε)
    (hb : law (M := M) K g (fun U => event z 1 c d U ∧ ¬ Meets z B c d U) ≤ 2*ε)
    (ht : law (M := M) K g (event z 2 c d) ≤ ε) :
    boxExitFailure K g M z A B r t ≤ 5*ε := by
  refine le_trans ?_ (show 2*ε+2*ε+ε ≤ 5*ε by linarith)
  unfold law at ha hb ht
  rw [← jointDonorProb_eq] at ha hb ht
  refine le_trans (jointDonorProb_union_three _ _ (nonneg hK hg) ?_)
    (add_le_add (add_le_add ha hb) ht)
  rintro ⟨Q,ω⟩ ⟨hno,hQ⟩
  have h₁ := one_of_exit hQ (show Q ≤ Q ⊔ ω from le_sup_left) hr hd
  by_cases hA : Meets z A c d (Q ⊔ ω)
  · by_cases hB : Meets z B c d (Q ⊔ ω)
    · exact Or.inr (Or.inr (by_contra fun h => hno (weld_of_meets hw hn hA hB h)))
    exact Or.inr (Or.inl ⟨h₁,hB⟩)
  exact Or.inl ⟨h₁,hA⟩

end TFIMCKG.Wire
