module

public import TFIMCKG.DisorderedBGPoissonSusceptibility
public import TFIMCKG.NewResults.Queries.Geometry

/-!
# Spatial decay for the period-one donor

Appendix L.1.3, p. 154, L5727. The finite Simon–Lieb bound on the torus
allows arbitrary times at both endpoints. For free boundaries embed the
square in a torus on the same mesh. In either geometry, squares too small
to contain the contracting shell have diameter at most one block.
-/

public section
namespace TFIMCKG
open Filter

private theorem slabDonor_le_torus {L N n : ℕ} (h : L ≤ N)
    {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (x y : Site L) (s t : Fin (n+1)) :
    criticalMeshFullPair L n .free K g x y s t ≤
      criticalMeshFullPair N n .periodic K g
        (upperSquareSiteEmbedding h x) (upperSquareSiteEmbedding h y) s t := by
  let a : FKTrotterVertex L n ↪ FKTrotterVertex N n :=
    (upperSquareSiteEmbedding h).prodMap (Function.Embedding.refl _)
  let e : FKTrotterEdge L n .free ↪ FKTrotterEdge N n .periodic :=
    ((upperSquareBondEmbedding h .periodic).prodMap (Function.Embedding.refl _)).sumMap a
  refine fieldCut_FK_embedding a e fkTrotterSrc fkTrotterDst fkTrotterSrc fkTrotterDst
    (fkTrotterCoupling K g) (fkTrotterCoupling K g) (fkTrotterCoupling_nonneg hK hg)
    ?_ ?_ (x,s) (y,t)
  · rintro (⟨z,u⟩|⟨z,u⟩) <;> rfl
  · rintro (⟨z,u⟩|⟨z,u⟩)
    · rcases upperSquareEdgeIncidence h .periodic z with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inl ⟨Prod.ext h₁ rfl, Prod.ext h₂ rfl⟩
      · exact Or.inr ⟨Prod.ext h₁ rfl, Prod.ext h₂ rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩

private theorem slabDonor_mesh_geometric {L n r : ℕ} {K g : ℝ} (b : Boundary)
    (hL : 2*r+3 ≤ L)
    (hK : 0 ≤ K) (hg : 0 < g) (hc : criticalMeshExitCoeff r n K g ≤ 1/2)
    (x y : Site L) (s t : Fin (n+1)) :
    criticalMeshFullPair L n b K g x y s t ≤
      (1/2 : ℝ) ^ (disorderedLatticeDistance b x y / (2*r+1)) := by
  cases b with
  | periodic =>
    let _ : NeZero L := ⟨by omega⟩
    exact disorderedSimonTorus_mesh_geometric hL n K g hK hg hc (x,s) (y,t)
  | free =>
    have h : L ≤ 2*L := by omega
    let _ : NeZero (2*L) := ⟨by omega⟩
    refine (slabDonor_le_torus h hK hg x y s t).trans ?_
    rw [← disordered_free_embed_torus_distance h le_rfl x y]
    exact disorderedSimonTorus_mesh_geometric (hL.trans h) n K g hK hg hc
      (upperSquareSiteEmbedding h x,s) (upperSquareSiteEmbedding h y,t)

private theorem slabDonor_small {L r : ℕ} (b : Boundary) (hL : L < 2*r+3) (x y : Site L) :
    1 ≤ 2 * Real.exp (-(((2*r+1 : ℕ) : ℝ) / Real.log 2)⁻¹ * (rodBoxDistance b x y : ℝ)) := by
  have haxis (u v : Fin L) : disorderedCoordinateDistance b u v ≤ 2*r+1 := by
    cases b <;> simp only [disorderedCoordinateDistance, Nat.dist, min_le_iff] <;> omega
  have hd : rodBoxDistance b x y ≤ 2*r+1 := max_le (haxis _ _) (haxis _ _)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [inv_div, neg_mul, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _),
    ← Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (Real.log 2 / ((2*r+1 : ℕ) : ℝ)) * ((2*r+1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity)
    _ = _ := div_mul_cancel₀ _ (by positivity)

/-- The period-one donor at strictly subcritical coupling has uniform spatial
decay for both spatial boundaries and arbitrary pairs of mesh times. -/
theorem slabDonor_decay_of_BGPoissonFree (hBG : DisorderedBGPoissonFreeSharpness)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) (hlt : K < tfimThermalCriticalCoupling g) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (L : ℕ) (b : Boundary), ∀ᶠ n : ℕ in atTop,
      ∀ (x y : Site L) (s t : Fin (n+1)),
        disorderedIsingZeroTwoPoint (fkTrotterSrc (M := n) (b := b)) fkTrotterDst
          (fkTrotterCoupling K g) (x,s) (y,t) ≤ C * Real.exp (-c * (rodBoxDistance b x y : ℝ)) := by
  have hχ := disorderedSusceptibilitySharpness_of_BGPoissonFree hBG K g hK hg hlt
  obtain ⟨r,hr⟩ := disordered_exists_strict_simon_shell_of_susceptibility K g hK hg hχ
  have hm := (criticalMeshExitCoeff_tendsto r K g hK hg).eventually_lt_const hr
  let ξ := ((2*r+1 : ℕ) : ℝ) / Real.log 2
  have hξ : 0 < ξ := div_pos (by positivity) (Real.log_pos (by norm_num))
  refine ⟨2, ξ⁻¹, by norm_num, inv_pos.mpr hξ, fun L b => ?_⟩
  filter_upwards [hm] with n hn
  intro x y s t
  rw [disorderedZeroTwoPoint_eq_FK]
  rcases lt_or_ge L (2*r+3) with hL | hL
  · exact (criticalMeshFullPair_mem_unit L n b K g hK hg x y s t).2.trans
      (slabDonor_small b hL x y)
  refine (slabDonor_mesh_geometric b hL hK hg hn.le x y s t).trans
    ((disordered_half_pow_blocks_exp (2*r+1) _ (Nat.succ_pos _)).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hd : rodBoxDistance b x y ≤ disorderedLatticeDistance b x y :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  change -(disorderedLatticeDistance b x y : ℝ) / ξ ≤ -ξ⁻¹ * (rodBoxDistance b x y : ℝ)
  rw [div_eq_mul_inv, neg_mul, neg_mul, mul_comm ξ⁻¹, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (inv_pos.mpr hξ).le

end TFIMCKG
