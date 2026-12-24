module

public import TFIMCKG.NewResults.Wire.Triple
public import TFIMCKG.NewResults.Wire.Double

/-!
# Finite uniqueness of the component reaching a distant boundary

Appendix J.9.3, p. 140, L5387–5389. Choose the comparison radii far
enough apart to suppress three components at the intermediate disk.
The result is uniform on all sufficiently large rectangles, already
at any mesh with at least two slots.
-/

public section
namespace TFIMCKG.Wire

theorem two_small {K g : ℝ} (hK : 0 < K) (hg : 0 < g) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, r ≤ N ∧ ∀ {w n M : ℕ} [NeZero w] [NeZero n], N ≤ w → N ≤ n → 1 ≤ M →
      ∀ z : CylinderVertex w n, law (M := M) K g (event z 2 r N) ≤ ε := by
  have hp := toll_pos hK g r
  let δ := min (ε/4) (ε/4 * toll K g r)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ / toll K g r + δ + δ ≤ ε := by
    have h : δ / toll K g r ≤ ε/4 := (div_le_iff₀ hp).mpr (min_le_right _ _)
    have h' : δ ≤ ε/4 := min_le_left _ _
    linarith only [h,h',hε]
  choose L _ ht using fun i => triple_small hK hg i hδ
  let f (i) := 8*i+20+L i
  have hf (i) : 8*i+20 ≤ f i := Nat.le_add_right _ _
  obtain ⟨N,hN⟩ := scales hK hg hδ 2 r f
  refine ⟨4*N+6+r,by omega,?_⟩
  intro w n M _ _ hw hn hM z
  obtain ⟨a,b,c,d,ha,hb,hc,h₁,h₂,h₃,h₄⟩ := hN M z
  have h₅ := (hf a).trans hb
  have h₆ := (hf b).trans hc
  have h₇ := (hf c).trans h₁
  have hl : L c ≤ d := (Nat.le_add_left (L c) _).trans h₁
  refine le_trans (disjoint_test hK hg (by omega) (by omega) hM z
    ha (by omega) h₆ (by omega) (by omega) (hf d) h₃ h₄ ?_) hd
  exact (event_mono hK hg M z 3 le_rfl hl).trans
    (ht c (by omega) (by omega) hM z)

end TFIMCKG.Wire
