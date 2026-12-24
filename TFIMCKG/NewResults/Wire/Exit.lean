module

public import TFIMCKG.NewResults.Wire.Weld

/-!
# Uniform tightness of parity reach on a welding failure

Appendix J.9.2–3, pp. 139–140, L5373–5396. First fix a trial count
for each possible inner radius. Require enough space both for these
trials and for uniqueness at the later radius. The four selected
radii can depend on the mesh, but the containing disk is fixed before
either period or the mesh is given.
-/

public section
namespace TFIMCKG.Wire
open Filter
open scoped Classical

variable {K g ε : ℝ}

theorem uniform_exit (hK : 0 < K) (hg : 0 < g) (r : ℕ) (hε : 0 < ε) :
    ∃ N : ℕ, r ≤ N ∧ ∀ {w n M : ℕ} [NeZero w] [NeZero n],
      4*N+4 ≤ w → 4*N+4 ≤ n → 1 ≤ M →
      ∀ (z : CylinderVertex w n) (A B : Set (CylinderVertex w n)),
        ChartArm z A → ChartArm z B → boxExitFailure K g M z A B r N ≤ ε := by
  let δ := ε/5
  have hδ : 0 < δ := div_pos hε (by norm_num)
  choose L _ ht using fun i => two_small hK hg i hδ
  choose m hm using fun i => exists_nat_gt (1 / (toll K g i * δ))
  have hm' (i) : 1 ≤ m i * (toll K g i * δ) :=
    ((div_lt_iff₀ (mul_pos (toll_pos hK g i) hδ)).mp (hm i)).le
  let f (i) := 2*i+1 + L i + (m i+1)*(2*i+6)
  have hf (i) : 2*i+1 ≤ f i := by unfold f; omega
  obtain ⟨N,hN⟩ := scales hK hg hδ 1 r f
  refine ⟨N+r,by omega,?_⟩
  intro w n M _ _ hw hn hM z A B hA hB
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hdN,_,hp⟩ := hN M z
  have h₁ := (hf a).trans hb
  have h₂ := (hf b).trans hc
  have h₃ := (hf c).trans hd
  have hl : L c ≤ d := by unfold f at hd; omega
  have hr : (m a+1)*(2*a+6) ≤ b := by unfold f at hb; omega
  have hu := (event_mono hK hg M z 2 le_rfl hl).trans
    (ht c (by omega) (by omega) hM z)
  have miss' {X} (hx : ChartArm z X) :=
    miss hK hg hδ hx (by omega) (by omega) hM (hm' a) hr (by omega) (by omega)
      (by omega) (hf d) hp
  exact (failure hK hg (by omega) (by omega) (by omega) (by omega)
    (miss' hA) (miss' hB) hu).trans_eq (by unfold δ; ring)

/-- The finite bound suffices for every fixed aspect and successive limit. -/
theorem exits (hK : 0 < K) (hg : 0 < g) : boxExitBound K g := by
  intro k hk r ε hε
  obtain ⟨N,hN,he⟩ := uniform_exit hK hg r hε
  refine ⟨N,hN,?_⟩
  filter_upwards [eventually_ge_atTop (4*N+4)] with w hw
  filter_upwards [eventually_ge_atTop 1] with M hM _ _
  exact he hw (hw.trans (Nat.le_mul_of_pos_right _ hk)) hM

end TFIMCKG.Wire
