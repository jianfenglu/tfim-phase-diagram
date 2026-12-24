module

public import TFIMCKG.NewResults.Wire.Law
public import TFIMCKG.NewResults.Wire.Leaves
public import TFIMCKG.NewResults.Wire.Packing
public import TFIMCKG.NewResults.Wire.Rim

/-!
# Uniform suppression of three escaping components

Appendix J.9.3, p. 140, L5389. Wire each trial box separately and use
translation invariance to compare all the trials with the same event.
The expected number of encounters is bounded by the expected number
of occupied exits, up to the leaf counting factor. A square grid of
trials then gives a bound uniform in the mesh and both spatial periods.
-/

public section
namespace TFIMCKG.Wire

variable {K g : ℝ}

/-- On an m by m grid the number of trial boxes grows quadratically,
while the rim of the enclosing window grows linearly in m. -/
private theorem triple_density {w n M : ℕ} [NeZero w] [NeZero n]
    (hK : 0 < K) (hg : 0 < g) (z : CylinderVertex w n) (r m : ℕ)
    (hw : 4*((m+1)*(2*r+4))+4 ≤ w) (hn : 4*((m+1)*(2*r+4))+4 ≤ n) (hM : 1 ≤ M) :
    let R := (m+1)*(2*r+4)
    (m : ℝ)^2 * (toll K g r * law (M := M) K g (event z 3 r (4*R+4))) ≤
      8*K * (32 * (↑(R+3 : ℕ) : ℝ)) := by
  intro R
  change 4*R+4 ≤ w at hw
  change 4*R+4 ≤ n at hn
  obtain ⟨c,hd,hsub,_⟩ := exists_centeredBox_packing z r m
    (show R ≤ w by omega) (show R ≤ n by omega)
  let D (i : Fin m × Fin m) := window M (c i) r
  let A (i : Fin m × Fin m) (U : CylinderShape w n M) :=
    Fork (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) U (D i) (window M z (R+2))
  have hdis : Pairwise fun i j => Disjoint (D i) (D j) :=
    fun _ _ hij => Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (hd hij) hx hy
  have hinner (i) : D i ⊆ window M z R := Set.preimage_mono (hsub i)
  have houter (i) : window M z (R+2) ⊆ window M (c i) (4*R+4) := by
    have hc : c i ∈ centeredBox z R := hsub i (by simp [centeredBox])
    exact Set.preimage_mono ((centeredBox_subset_add_of_mem (s := R+2)
      (mem_centeredBox_symm hc)).trans (centeredBox_mono _ (by omega)))
  have lower (i) : toll K g r * law (M := M) K g (event z 3 r (4*R+4)) ≤
      law K g (A i) := by
    rw [← law_event_eq K g M z (c i) 3 r (4*R+4)]
    refine wire_disk hK hg (by omega) (by omega) hM (c i) r ?_
    intro U W hu ha hs _
    exact fork_of_several ((hinner i).trans (window_mono M z (Nat.le_add_right R 2)))
      (fun x hx => window_deep M z R U x (hinner i hx))
      (Several.mono hu Set.Subset.rfl (houter i)) ha hs
  obtain ⟨S,hS,hcross⟩ := exists_centeredBox_rim z (R+2)
  have hle (e : CylinderEdge w n) (_ : e ∈ S) : cylinderCoupling K K K e ≤ K := by
    rcases e with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [cylinderCoupling, axialCoupling]
  have upper := sum_donorMass_ports_le cylinderSrc cylinderDst M hg hK.le
    (cylinderCoupling_nonneg hK.le hK.le hK.le) S hle A
    (fork_count M z R S hcross D hinner hdis)
  have hc : (S.card : ℝ) ≤ 32 * (↑(R+3 : ℕ) : ℝ) := by exact_mod_cast hS
  calc
    _ = ∑ _ : Fin m × Fin m, toll K g r * law (M := M) K g (event z 3 r (4*R+4)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, sq]
    _ ≤ ∑ i, law K g (A i) := Finset.sum_le_sum fun i _ => lower i
    _ ≤ 8*K*S.card := upper
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

/-- A common radius for the three-component bound, chosen before either
spatial period, the number of mesh steps, or the center. -/
theorem triple_small (hK : 0 < K) (hg : 0 < g) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, r ≤ N ∧ ∀ {w n M : ℕ} [NeZero w] [NeZero n], N ≤ w → N ≤ n → 1 ≤ M →
      ∀ z : CylinderVertex w n, law (M := M) K g (event z 3 r N) ≤ ε := by
  have ht := toll_pos hK g r
  obtain ⟨m,hm⟩ := exists_nat_gt (8*K*32*(4*(r : ℝ)+11) / (toll K g r * ε))
  have hmpos : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hs := (div_lt_iff₀ (mul_pos ht hε)).mp hm
  let R := (m+1)*(2*r+4)
  have hr : 2*r+4 ≤ R := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hsize : R+3 ≤ m*(4*r+11) := by
    have hm' := Nat.cast_pos.mp hmpos
    have hd : 2*r+4 ≤ m*(2*r+4) := Nat.le_mul_of_pos_left _ hm'
    unfold R
    rw [Nat.succ_mul,show 4*r+11 = (2*r+4)+(2*r+4)+3 by omega,
      Nat.mul_add m ((2*r+4)+(2*r+4)) 3, Nat.mul_add m (2*r+4) (2*r+4)]
    omega
  have hR : (↑(R+3 : ℕ) : ℝ) ≤ (m : ℝ)*(4*(r : ℝ)+11) := by exact_mod_cast hsize
  refine ⟨4*R+4,by omega,?_⟩
  intro w n M _ _ hw hn hM z
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos hmpos) ht)
  rw [mul_assoc, mul_assoc]
  calc
    _ ≤ 8*K * (32 * (↑(R+3 : ℕ) : ℝ)) := triple_density hK hg z r m hw hn hM
    _ ≤ 8*K * (32 * ((m : ℝ)*(4*(r : ℝ)+11))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (by norm_num)) (by positivity)
    _ = (m : ℝ) * (8*K*32*(4*(r : ℝ)+11)) := by ring
    _ ≤ (m : ℝ) * ((m : ℝ) * (toll K g r * ε)) := mul_le_mul_of_nonneg_left hs.le hmpos.le
    _ = _ := by ring

end TFIMCKG.Wire
