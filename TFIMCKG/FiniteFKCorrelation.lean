module
public import TFIMCKG.FiniteFKAssociation

/-! Exact identification of a free two-point spin correlation with physical
FK connectivity, including finite periodic time meshes. -/

@[expose] public noncomputable section

namespace TFIMCKG
open scoped Classical BigOperators

variable {V E : Type*} [Fintype V] [Fintype E]

private def fkFlipCluster (src dst : E → V) (a : E → Bool) (u : V) (s : V → Bool) : V → Bool :=
  fun x => if fkIntrinsicConnected src dst a u x then !s x else s x

omit [Fintype V] [Fintype E] in
private theorem fkFlipCluster_involutive (src dst : E → V) (a : E → Bool) (u : V) :
    Function.Involutive (fkFlipCluster src dst a u) := by
  intro s
  funext x
  by_cases h : fkIntrinsicConnected src dst a u x <;> simp [fkFlipCluster, h]

omit [Fintype V] [Fintype E] in
private theorem fkFlipCluster_compatible {src dst : E → V} {a : E → Bool} (u : V)
    {s : V → Bool} (hs : fkColorCompatible src dst a s) :
    fkColorCompatible src dst a (fkFlipCluster src dst a u s) := by
  intro e he
  have h : fkIntrinsicConnected src dst a (src e) (dst e) :=
    Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩
  have hh : fkIntrinsicConnected src dst a u (src e) ↔ fkIntrinsicConnected src dst a u (dst e) :=
    ⟨fun p => Relation.EqvGen.trans _ _ _ p h,
      fun p => Relation.EqvGen.trans _ _ _ p (Relation.EqvGen.symm _ _ h)⟩
  by_cases hx : fkIntrinsicConnected src dst a u (src e)
  · simp [fkFlipCluster, hx, hh.mp hx, hs e he]
  · have hx' : ¬ fkIntrinsicConnected src dst a u (dst e) := fun h' => hx (hh.mpr h')
    simp [fkFlipCluster, hx, hx', hs e he]

omit [Fintype V] in
private theorem fkFlipCluster_bond (src dst : E → V) (J : E → ℝ)
    (a : E → Bool) (u : V) (s : V → Bool) :
    fkJointWeight src dst J a (fkFlipCluster src dst a u s) = fkJointWeight src dst J a s := by
  unfold fkJointWeight
  have h : fkColorCompatible src dst a (fkFlipCluster src dst a u s) ↔
      fkColorCompatible src dst a s := by
    constructor
    · intro h
      have hh := fkFlipCluster_compatible u h
      rw [fkFlipCluster_involutive src dst a u s] at hh
      exact hh
    · exact fkFlipCluster_compatible u
  rw [h]

private theorem fkColor_twoPoint_sum (src dst : E → V) (J : E → ℝ)
    (a : E → Bool) (u v : V) :
    (∑ s : V → Bool, (spin (s u) * spin (s v) : ℝ) * fkJointWeight src dst J a s) =
      fkFreeBondMarginal src dst J a * (if fkIntrinsicConnected src dst a u v then 1 else 0) := by
  by_cases h : fkIntrinsicConnected src dst a u v
  · simp only [h, ite_true, mul_one, fkFreeBondMarginal]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hc : fkColorCompatible src dst a s
    · rw [fkIntrinsicConnected_color_eq hc h]
      cases s v <;> norm_num [spin]
    · simp [fkJointWeight, hc]
  · simp only [h, ite_false, mul_zero]
    let F (s : V → Bool) := (spin (s u) * spin (s v) : ℝ) * fkJointWeight src dst J a s
    let φ : (V → Bool) ≃ (V → Bool) := ⟨fkFlipCluster src dst a u, fkFlipCluster src dst a u,
      fkFlipCluster_involutive src dst a u, fkFlipCluster_involutive src dst a u⟩
    have hflip (s : V → Bool) : F (φ s) = -F s := by
      change (spin (fkFlipCluster src dst a u s u) *
        spin (fkFlipCluster src dst a u s v) : ℝ) *
          fkJointWeight src dst J a (fkFlipCluster src dst a u s) = _
      have hu : fkIntrinsicConnected src dst a u u := Relation.EqvGen.refl _
      rw [fkFlipCluster_bond]
      dsimp [F, fkFlipCluster]
      simp only [hu, ite_true, h, ite_false]
      cases s u <;> cases s v <;> simp [spin]
    have he : (∑ s, F (φ s)) = ∑ s, F s := φ.sum_comp F
    simp_rw [hflip, Finset.sum_neg_distrib] at he
    change (∑ s, F s) = 0
    linarith

/-- Edwards–Sokal identity for the actual spin observable at any two
vertices: the spin correlation is the probability of intrinsic connection. -/
theorem fkFreeSpin_twoPoint_eq_connection (src dst : E → V) (J : E → ℝ) (u v : V) :
    (∑ s : V → Bool, (spin (s u) * spin (s v) : ℝ) * fkSpinWeight src dst J s) /
      (∑ s : V → Bool, fkSpinWeight src dst J s) =
    fkFreeAverage src dst J (fun a => if fkIntrinsicConnected src dst a u v then 1 else 0) := by
  rw [fkSpinExpectation_eq_joint]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun s a => fkJointWeight src dst J a s)]
  unfold fkFreeAverage fkFreePartition
  simp_rw [fkColor_twoPoint_sum]
  rfl

end TFIMCKG
