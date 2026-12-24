module

public import TFIMCKG.NewResults.Queries.Increment

/-!
# Four pinned masses compared by the mixed log derivative

The complex exterior coefficients have disappeared here. The law used
for the mixed derivative is one fixed nonnegative pinned array with two
signed fields. The bare weights of the changed pins cancel as a product.
-/

public section
namespace TFIMCKG

variable {L m N : ℕ} {b : Boundary} {S B : Finset (Site L)}
  {g h c C M M' d : ℝ} {p q : Site L → Prop}

/-- Exponentiate a mixed log bound before transporting the four fibers. -/
theorem MeshCovariance.product {w F G : MeshInterior S m N → ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (h : MeshCovariance b c C w)
    (hw : ∀ x, 0 ≤ w x) (hp : ∃ x, 0 < w x)
    (hF : MeshField p F M) (hG : MeshField q G M')
    (hd : ∀ i j, p i → q j → d ≤ (rodBoxDistance b i j : ℝ)) :
    let Z := tiltedPartition w F G
    Z 1 1 * Z 0 0 ≤ Real.exp (M * M' * (C * Real.exp (-c*d))) * (Z 1 0 * Z 0 1) := by
  intro Z
  have hp' (s t) : 0 < Z s t := tiltedPartition_pos F G hw hp s t
  have hl := (abs_le.mp (h.four_corners hw hp hC hc hF hG hd)).2
  apply (Real.log_le_log_iff (mul_pos (hp' _ _) (hp' _ _))
    (mul_pos (Real.exp_pos _) (mul_pos (hp' _ _) (hp' _ _)))).mp
  rw [Real.log_mul (hp' _ _).ne' (hp' _ _).ne',
    Real.log_mul (Real.exp_pos _).ne' (mul_pos (hp' _ _) (hp' _ _)).ne',
    Real.log_exp, Real.log_mul (hp' _ _).ne' (hp' _ _).ne']
  unfold Z
  linarith only [hl]

private theorem transport_cross {T T₁ T₂ T₃ Z Z₁ Z₂ Z₃ W W₁ W₂ W₃ A : ℝ}
    (ht : 0 < T) (ht₁ : 0 ≤ T₁) (ht₂ : 0 ≤ T₂) (he : T₃*T = T₁*T₂)
    (h : W*T = T*Z) (h₁ : W₁*T = T₁*Z₁) (h₂ : W₂*T = T₂*Z₂)
    (h₃ : W₃*T = T₃*Z₃) (hz : Z₃*Z ≤ A*(Z₁*Z₂)) : W₃*W ≤ A*(W₁*W₂) := by
  apply le_of_mul_le_mul_right _ (mul_pos ht ht)
  calc
    _ = (W₃*T)*(W*T) := by ring
    _ = (T₁*T₂)*(Z₃*Z) := by rw [h₃, h, mul_mul_mul_comm, he]
    _ ≤ (T₁*T₂)*(A*(Z₁*Z₂)) := mul_le_mul_of_nonneg_left hz (mul_nonneg ht₁ ht₂)
    _ = A*((T₁*Z₁)*(T₂*Z₂)) := by ring
    _ = _ := by rw [← h₁, ← h₂]; ring

private theorem meshPinTime_nonneg (hg : 0 < g) (hh : 0 < h)
    (P : Finset ↥S) (z : MeshQuery S B m N) : 0 ≤ meshPinTime g h P z :=
  Finset.prod_nonneg fun _ _ => meshRodTime_nonneg g h hg hh _ _ _

/-- Two disjoint changes to frozen data, allowed to alter terminal pins
inside P. No positivity assumption on any of the four events is needed. -/
theorem mesh_pinned_cross (b : Boundary) (K : ℝ) (hg : 0 < g) (hh : 0 < h)
    (hm : 0 < m) (hN : 0 < N) (P : Finset ↥S) (z u v w : MeshQuery S B m N)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hcov : 0 < queryMass (meshQueryWeight b K g h S B) P z →
      MeshCovariance b c C (meshPinnedWeight b K g h P z))
    (hu : (∀ i : ↥S, i ∉ P → z.1.1 i.val = u.1.1 i.val) ∧ z.1.2 = u.1.2)
    (hv : (∀ i : ↥S, i ∉ P → z.1.1 i.val = v.1.1 i.val) ∧ z.1.2 = v.1.2)
    (hw : (∀ i : ↥S, i ∉ P → z.1.1 i.val = w.1.1 i.val) ∧ z.1.2 = w.1.2)
    (ht : meshPinTime g h P w * meshPinTime g h P z = meshPinTime g h P u * meshPinTime g h P v)
    (hsp : ∀ x, meshFrozenAction b K h P w x + meshFrozenAction b K h P z x =
      meshFrozenAction b K h P u x + meshFrozenAction b K h P v x)
    (hF : MeshField p (fun x => meshFrozenAction b K h P u x - meshFrozenAction b K h P z x) M)
    (hG : MeshField q (fun x => meshFrozenAction b K h P v x - meshFrozenAction b K h P z x) M')
    (hd : ∀ i j, p i → q j → d ≤ (rodBoxDistance b i j : ℝ)) :
    let W := queryMass (meshQueryWeight b K g h S B (m := m) (N := N)) P
    W w * W z ≤ Real.exp (M*M'*(C * Real.exp (-c*d))) * (W u * W v) := by
  intro W
  have hnn := meshQueryWeight_nonneg (m := m) (N := N) b K g h hg hh S B
  rcases (queryMass_nonneg hnn P z).eq_or_lt with hz | hz
  · change 0 = W z at hz
    rw [← hz, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (queryMass_nonneg hnn _ _) (queryMass_nonneg hnn _ _))
  let F := fun x => meshFrozenAction b K h P u x - meshFrozenAction b K h P z x
  let G := fun x => meshFrozenAction b K h P v x - meshFrozenAction b K h P z x
  have hnon := meshPinnedWeight_nonneg b K g h hg hh P z
  have hp : ∃ x, 0 < meshPinnedWeight b K g h P z x := by
    by_contra! hn
    have hle := Finset.sum_nonpos (s := Finset.univ) fun x _ => hn x
    rw [sum_meshPinnedWeight] at hle
    exact hz.not_ge hle
  have hbound := MeshCovariance.product hc hC (hcov hz) hnon hp hF hG hd
  have H := meshPinTime_transport b K g h P z
  refine transport_cross (meshPinTime_pos b K g h hg hh hm hN P z hz)
    (meshPinTime_nonneg hg hh P u) (meshPinTime_nonneg hg hh P v) ht
    (H z (fun _ _ => rfl) rfl F G 0 0 ?_)
    (H u hu.1 hu.2 F G 1 0 ?_) (H v hv.1 hv.2 F G 0 1 ?_)
    (H w hw.1 hw.2 F G 1 1 ?_) hbound
  · intro x
    ring
  · intro x
    unfold F meshFrozenAction
    ring
  · intro x
    unfold G meshFrozenAction
    ring
  · intro x
    have h' := hsp x
    unfold F G meshFrozenAction
    unfold meshFrozenAction at h'
    linarith only [h']

end TFIMCKG
